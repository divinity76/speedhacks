
#define TARGET_STARCRAFT 1
#define TARGET_VALHALLA 2
#define TARGET TARGET_VALHALLA
#if TARGET == TARGET_VALHALLA
// TODO: seems there are 3 important RDTSC instructions we need to hook: 
// 0x00007FF62384BEBF
// 0x00007FF62384C1D8
// 0x00007FF62394EB7C
#endif
#include "pch.h"
#define WIN32_LEAN_AND_MEAN
#include <Windows.h>
#include <winternl.h>
#include <MinHook.h>

#include <iostream>
#include <atomic>
#include <cmath>        // llround
#include <cstdint>
#include <cstdio>
#include <string>
#include <string_view>
#include <unordered_map>
#include <stdexcept>
#include <limits>
#include <iterator>
#include <mutex>
#include <memory>
#include <algorithm>
#include <vector>
#include <cstring>  // std::memcmp
#include <intrin.h> // __rdtsc
#ifdef min
#undef min
#endif
#undef max // wtf msvc defines max, breaking std::numeric_limits<...>::max()

// ---------- simple logging ----------
#define _CRT_SECURE_NO_WARNINGS
using std::string;
using std::string_view;

using QueryUnbiasedInterruptTimeFn = BOOL(WINAPI*)(PULONGLONG);
using QueryUnbiasedInterruptTimePreciseFn = VOID(WINAPI*)(PULONGLONG);
using QueryInterruptTimePreciseFn = VOID(WINAPI*)(PULONGLONG);
using NtQueryPerformanceCounterFn = NTSTATUS(NTAPI*)(PLARGE_INTEGER, PLARGE_INTEGER);

namespace {
constexpr NTSTATUS kStatusSuccess = static_cast<NTSTATUS>(0x00000000L);
constexpr NTSTATUS kStatusInvalidParameter = static_cast<NTSTATUS>(0xC000000DL);
constexpr NTSTATUS kStatusUnsuccessful = static_cast<NTSTATUS>(0xC0000001L);
constexpr bool NtSuccess(NTSTATUS status) { return status >= 0; }

struct WindowTitleFinder {
    DWORD pid{};
    std::wstring title;
};

struct NotificationData {
    std::wstring text;
};

struct NotificationPayload {
    std::wstring text;
};

constexpr wchar_t kNotifyClassName[] = L"SpeedDLL.BlinkNotification";
constexpr UINT_PTR kNotifyTimerId = 1;
constexpr UINT kNotifyDurationMs = 2000;
constexpr int kNotifyMargin = 20;
std::once_flag g_notifyClassOnce;

static BOOL CALLBACK EnumWindowTitleProc(HWND hwnd, LPARAM lParam)
{
    auto* info = reinterpret_cast<WindowTitleFinder*>(lParam);
    DWORD windowPid = 0;
    GetWindowThreadProcessId(hwnd, &windowPid);
    if (windowPid != info->pid) return TRUE;
    if (!IsWindowVisible(hwnd)) return TRUE;

    const int length = GetWindowTextLengthW(hwnd);
    if (length <= 0) return TRUE;

    std::wstring title(static_cast<size_t>(length) + 1, L'\0');
    const int written = GetWindowTextW(hwnd, title.data(), length + 1);
    if (written <= 0) return TRUE;
    title.resize(static_cast<size_t>(written));
    info->title = std::move(title);
    return FALSE;
}
}

constexpr double kDefaultSpeedFactor = 1.0;
constexpr double kSpeedStep = 0.3;
constexpr double kMinSpeedFactor = 0.1;
constexpr UINT HOTKEY_ID_DECREASE = 1;
constexpr UINT HOTKEY_ID_INCREASE = 2;
constexpr UINT HOTKEY_ID_INCREASE_SHIFT = 3;
constexpr UINT HOTKEY_ID_INCREASE_NUMPAD = 4;
constexpr UINT HOTKEY_ID_DECREASE_NUMPAD = 5;
constexpr UINT HOTKEY_MODIFIERS = MOD_CONTROL;
constexpr UINT HOTKEY_MODIFIERS_SHIFT = MOD_CONTROL | MOD_SHIFT;
constexpr UINT HOTKEY_VK_DECREASE = VK_OEM_MINUS;
constexpr UINT HOTKEY_VK_INCREASE = VK_OEM_PLUS;
constexpr UINT HOTKEY_VK_INCREASE_NUMPAD = VK_ADD;
constexpr UINT HOTKEY_VK_DECREASE_NUMPAD = VK_SUBTRACT;


// ---- Time helpers: FILETIME <-> Unix seconds, UTC <-> Local ----
static double FileTimeToUnixTime(const FILETIME* ftUtc) {
    if (!ftUtc) return std::numeric_limits<double>::quiet_NaN();
    ULARGE_INTEGER uli;
    uli.LowPart = ftUtc->dwLowDateTime;
    uli.HighPart = ftUtc->dwHighDateTime;

    // 100-ns ticks since 1601-01-01
    const long double ticks = static_cast<long double>(uli.QuadPart);
    constexpr long double TICKS_PER_SEC = 10000000.0L;
    constexpr long double EPOCH_DIFF_SEC = 11644473600.0L; // 1601 -> 1970

    return static_cast<double>(ticks / TICKS_PER_SEC - EPOCH_DIFF_SEC);
}

static bool UnixTimeToFileTimeUTC(double unixSeconds, FILETIME* outUtcFt) {
    if (!outUtcFt || !std::isfinite(unixSeconds)) return false;

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    constexpr long double EPOCH_DIFF_SEC = 11644473600.0L;

    long double sec1601 = static_cast<long double>(unixSeconds) + EPOCH_DIFF_SEC;
    if (sec1601 < 0.0L) return false;

    long double ticksLD = sec1601 * TICKS_PER_SEC;

    constexpr long double U64_MAX_LD =
        static_cast<long double>(std::numeric_limits<unsigned long long>::max());
    if (ticksLD > U64_MAX_LD) return false;

    unsigned long long ticks = static_cast<unsigned long long>(ticksLD + 0.5L);
    ULARGE_INTEGER uli; uli.QuadPart = ticks;
    outUtcFt->dwLowDateTime = uli.LowPart;
    outUtcFt->dwHighDateTime = uli.HighPart;
    return true;
}

static bool LocalSystemTimeToUnixTime(const SYSTEMTIME* stLocal, double* outUnix) {
    if (!stLocal || !outUnix) return false;

    SYSTEMTIME stUtc{};
    if (!TzSpecificLocalTimeToSystemTime(nullptr, stLocal, &stUtc)) return false;

    FILETIME ftUtc{};
    if (!SystemTimeToFileTime(&stUtc, &ftUtc)) return false;

    *outUnix = FileTimeToUnixTime(&ftUtc);
    return std::isfinite(*outUnix);
}

// Convert UTC Unix seconds -> local SYSTEMTIME
static bool UnixTimeToLocalSystemTime(double unixSeconds, SYSTEMTIME* outLocalSt) {
    if (!outLocalSt || !std::isfinite(unixSeconds)) return false;

    FILETIME ftUtc{};
    if (!UnixTimeToFileTimeUTC(unixSeconds, &ftUtc)) return false;

    SYSTEMTIME stUtc{};
    if (!FileTimeToSystemTime(&ftUtc, &stUtc)) return false;

    SYSTEMTIME stLocal{};
    if (!SystemTimeToTzSpecificLocalTime(nullptr, &stUtc, &stLocal)) return false;

    *outLocalSt = stLocal;
    return true;
}

static string temp_log_path()
{
    static string cached = [] {
        wchar_t wbuf[MAX_PATH];
        DWORD len = GetTempPathW(static_cast<DWORD>(std::size(wbuf)), wbuf);
        if (len == 0 || len > MAX_PATH) {
            return string("SpeedDLL.log");
        }
        std::wstring tempDir(wbuf, len);
        if (!tempDir.empty() && (tempDir.back() == L'\\' || tempDir.back() == L'/')) {
            tempDir.pop_back();
        }
        std::wstring filePath = tempDir + L"\\SpeedDLL.log";
        int required = WideCharToMultiByte(CP_UTF8, 0, filePath.c_str(), -1, nullptr, 0, nullptr, nullptr);
        if (required <= 0) {
            return string("SpeedDLL.log");
        }
        string utf8(static_cast<size_t>(required - 1), '\0');
        WideCharToMultiByte(CP_UTF8, 0, filePath.c_str(), -1, utf8.data(), required, nullptr, nullptr);
        return utf8;
    }();
    return cached;
}

static void file_put_contents(const string_view path, const string_view content)
{
    FILE* fp = nullptr;
    const string actualPath(path);
    fopen_s(&fp, actualPath.c_str(), "a+b");
    if (fp) {
        fwrite(content.data(), 1, content.size(), fp);
        fclose(fp);
    }
}

static void log_message(std::string_view content)
{
    if(content.empty()){
        return;
	}
    std::cout << content;
    if(content[content.size() - 1] != '\n') {
        std::cout << std::endl;
	}
    file_put_contents(temp_log_path(), content);
}

static string WideToUtf8(std::wstring_view input)
{
    if (input.empty()) return {};
    int required = WideCharToMultiByte(CP_UTF8, 0, input.data(), static_cast<int>(input.size()), nullptr, 0, nullptr, nullptr);
    if (required <= 0) return {};
    string utf8(static_cast<size_t>(required), '\0');
    WideCharToMultiByte(CP_UTF8, 0, input.data(), static_cast<int>(input.size()), utf8.data(), required, nullptr, nullptr);
    return utf8;
}
static std::wstring Utf8ToWide(std::string_view input)
{
    if (input.empty()) return {};

    // Ask Windows how many UTF-16 code units we need
    int required = MultiByteToWideChar(
        CP_UTF8,
        MB_ERR_INVALID_CHARS,              // fail on invalid UTF-8
        input.data(),
        static_cast<int>(input.size()),    // use size; std::string_view may contain nulls
        nullptr,
        0
    );
    if (required <= 0) return {};

    std::wstring wide(static_cast<size_t>(required), L'\0');

    // Convert for real
    int written = MultiByteToWideChar(
        CP_UTF8,
        MB_ERR_INVALID_CHARS,
        input.data(),
        static_cast<int>(input.size()),
        wide.data(),
        required
    );
    if (written <= 0) return {};           // conversion failed unexpectedly

    // (written should equal required; if you want to be defensive:)
    if (written != required) wide.resize(static_cast<size_t>(written));

    return wide;
}

static string get_process_path_utf8()
{
    std::wstring buffer(MAX_PATH, L'\0');
    DWORD len = 0;
    while (true) {
        len = GetModuleFileNameW(nullptr, buffer.data(), static_cast<DWORD>(buffer.size()));
        if (len == 0) return {};
        if (len < buffer.size() - 1) break;
        buffer.resize(buffer.size() * 2, L'\0');
    }
    buffer.resize(len);
    return WideToUtf8(buffer);
}

static string get_main_window_title_utf8()
{
    WindowTitleFinder data{ GetCurrentProcessId(), {} };
    EnumWindows(EnumWindowTitleProc, reinterpret_cast<LPARAM>(&data));
    return WideToUtf8(data.title);
}

static void log_startup_info()
{
    string exe = get_process_path_utf8();
    if (!exe.empty()) {
        const std::string line = std::string("Process path: ") + exe + "\n";
        log_message(line);
    } else {
        log_message("Process path: <unavailable>\n");
    }
    string title = get_main_window_title_utf8();
    if (!title.empty()) {
        const std::string line = std::string("Main window title: ") + title + "\n";
        log_message(line);
    } else {
        log_message("Main window title: <unavailable>\n");
    }
}

static LRESULT CALLBACK NotificationWndProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam)
{
    switch (msg) {
    case WM_NCCREATE: {
        auto* cs = reinterpret_cast<CREATESTRUCTW*>(lParam);
        SetWindowLongPtrW(hwnd, GWLP_USERDATA, reinterpret_cast<LONG_PTR>(cs->lpCreateParams));
        return TRUE;
    }
    case WM_CREATE:
        SetTimer(hwnd, kNotifyTimerId, kNotifyDurationMs, nullptr);
        return 0;
    case WM_TIMER:
        if (wParam == kNotifyTimerId) {
            KillTimer(hwnd, kNotifyTimerId);
            DestroyWindow(hwnd);
        }
        return 0;
    case WM_PAINT: {
        PAINTSTRUCT ps;
        HDC hdc = BeginPaint(hwnd, &ps);
        auto* data = reinterpret_cast<NotificationData*>(GetWindowLongPtrW(hwnd, GWLP_USERDATA));
        RECT rc;
        GetClientRect(hwnd, &rc);
        HBRUSH brush = CreateSolidBrush(RGB(32, 32, 32));
        FillRect(hdc, &rc, brush);
        DeleteObject(brush);
        SetBkMode(hdc, TRANSPARENT);
        SetTextColor(hdc, RGB(255, 255, 255));
        HFONT font = (HFONT)GetStockObject(DEFAULT_GUI_FONT);
        HFONT old = (HFONT)SelectObject(hdc, font);
        RECT textRect = rc;
        InflateRect(&textRect, -10, -6);
        if (data) {
            DrawTextW(hdc, data->text.c_str(), -1, &textRect, DT_SINGLELINE | DT_VCENTER | DT_CENTER | DT_NOPREFIX);
        }
        SelectObject(hdc, old);
        EndPaint(hwnd, &ps);
        return 0;
    }
    case WM_ERASEBKGND:
        return 1;
    case WM_NCHITTEST:
        return HTTRANSPARENT;
    case WM_DESTROY: {
        auto* data = reinterpret_cast<NotificationData*>(GetWindowLongPtrW(hwnd, GWLP_USERDATA));
        delete data;
        SetWindowLongPtrW(hwnd, GWLP_USERDATA, 0);
        PostQuitMessage(0);
        return 0;
    }
    default:
        break;
    }
    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

static void EnsureNotificationWindowClass()
{
    std::call_once(g_notifyClassOnce, [] {
        WNDCLASSEXW wc{};
        wc.cbSize = sizeof(wc);
        wc.style = CS_HREDRAW | CS_VREDRAW;
        wc.lpfnWndProc = NotificationWndProc;
        wc.hInstance = GetModuleHandleW(nullptr);
        wc.hCursor = LoadCursorW(nullptr, IDC_ARROW);
        wc.hbrBackground = nullptr;
        wc.lpszClassName = kNotifyClassName;
        RegisterClassExW(&wc);
    });
}

static DWORD WINAPI NotificationThreadProc(LPVOID param)
{
    std::unique_ptr<NotificationPayload> payload(static_cast<NotificationPayload*>(param));
    if (!payload || payload->text.empty()) return 0;

    EnsureNotificationWindowClass();

    HDC screenDC = GetDC(nullptr);
    RECT textRect{ 0,0,0,0 };
    DrawTextW(screenDC, payload->text.c_str(), -1, &textRect, DT_SINGLELINE | DT_CALCRECT | DT_NOPREFIX);
    ReleaseDC(nullptr, screenDC);

    int width = (textRect.right - textRect.left) + 24;
    int height = (textRect.bottom - textRect.top) + 18;
    width = std::max(width, 140);
    height = std::max(height, 40);

    auto* data = new NotificationData{ payload->text };

    const int screenWidth = GetSystemMetrics(SM_CXSCREEN);
    const int screenHeight = GetSystemMetrics(SM_CYSCREEN);
    const int x = std::max(0, screenWidth - width - kNotifyMargin);
    int y = kNotifyMargin;
    if (height + kNotifyMargin * 2 > screenHeight) {
        y = std::max(0, screenHeight - height - kNotifyMargin);
    }

    HWND hwnd = CreateWindowExW(
        WS_EX_TOPMOST | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE | WS_EX_LAYERED | WS_EX_TRANSPARENT,
        kNotifyClassName,
        L"",
        WS_POPUP,
        x,
        y,
        width,
        height,
        nullptr,
        nullptr,
        GetModuleHandleW(nullptr),
        data);

    if (!hwnd) {
        delete data;
        return 0;
    }

    SetLayeredWindowAttributes(hwnd, 0, 220, LWA_ALPHA);
    ShowWindow(hwnd, SW_SHOWNOACTIVATE);
    UpdateWindow(hwnd);

    MSG msg;
    while (GetMessageW(&msg, nullptr, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }

    return 0;
}

void blinkNotification(std::string_view message)
{
    std::wstring wide = Utf8ToWide(message);
    if (wide.empty()) return;

    auto* payload = new NotificationPayload{ std::move(wide) };
    HANDLE hThread = CreateThread(nullptr, 0, NotificationThreadProc, payload, 0, nullptr);
    if (hThread) {
        CloseHandle(hThread);
    } else {
        delete payload;
    }
}

// ---------- MinHook wrapper ----------
class Hooker {
public:
    Hooker() { MH_Initialize(); }
    ~Hooker() { disableAll(); MH_Uninitialize(); }

    // Resolve common WinAPI exports automatically (KernelBase -> Kernel32)
    bool createHook(std::string_view funcName, void* detour) {
        void* addr = resolveWinAPI(funcName);
        if (!addr) return false;
        return createHookAt(funcName, addr, detour);
    }

    // Resolve by specific module (e.g., L"user32.dll", "MessageBeep")
    bool createHook(std::wstring_view module, std::string_view funcName, void* detour) {
        void* addr = resolveInModule(module, funcName);
        if (!addr) return false;
        return createHookAt(funcName, addr, detour);
    }

    // Hook a known address (non-exported / pattern-scanned / internal functions)
    bool createHookAtAddress(std::string_view keyName, void* target, void* detour) {
        return createHookAt(keyName, target, detour);
    }

    // Get the original (trampoline) as a typed function pointer
    template <class Fn>
    Fn getOriginal(std::string_view funcName) const {
        auto it = entries.find(std::string(funcName));
        return (it == entries.end()) ? nullptr : reinterpret_cast<Fn>(it->second.trampoline);
    }

    bool enable(std::string_view funcName) {
        if (auto* e = find(funcName)) return MH_EnableHook(e->target) == MH_OK;
        return false;
    }
    bool disable(std::string_view funcName) {
        if (auto* e = find(funcName)) return MH_DisableHook(e->target) == MH_OK;
        return false;
    }
    void disableAll() {
        MH_DisableHook(MH_ALL_HOOKS);
        entries.clear();
    }

private:
    struct Entry { void* target{}; void* detour{}; void* trampoline{}; };
    std::unordered_map<std::string, Entry> entries;

    static void* resolveInModule(std::wstring_view mod, std::string_view name) {
        if (mod.empty() || name.empty()) return nullptr;
        HMODULE h = GetModuleHandleW(std::wstring(mod).c_str());
        if (!h) h = LoadLibraryW(std::wstring(mod).c_str()); // done outside DllMain (see Worker)
        if (!h) return nullptr;
        std::string sym{ name };
        return reinterpret_cast<void*>(GetProcAddress(h, sym.c_str()));
    }
    static void* resolveWinAPI(std::string_view name) {
        if (void* p = resolveInModule(L"KernelBase.dll", name)) return p;
        return resolveInModule(L"Kernel32.dll", name);
    }
    Hooker::Entry* find(std::string_view funcName) {
        auto it = entries.find(std::string(funcName));
        return (it == entries.end()) ? nullptr : &it->second;
    }
    bool createHookAt(std::string_view funcName, void* target, void* detour) {
        if (!target || !detour) return false;
        // Prevent double-create on same address
        for (auto const& [k, e] : entries)
            if (e.target == target) return true; // already hooked

        void* trampoline = nullptr;
        if (MH_CreateHook(target, detour, &trampoline) != MH_OK) return false;

        std::string key(funcName);
        auto [it, inserted] = entries.emplace(key, Entry{ target, detour, trampoline });
        Entry oldEntry{};
        const bool hadOldEntry = !inserted;
        if (hadOldEntry) {
            oldEntry = it->second;
            it->second = Entry{ target, detour, trampoline };
        }

        if (MH_EnableHook(target) != MH_OK) {
            if (inserted) {
                entries.erase(key);
            } else if (hadOldEntry) {
                it->second = oldEntry;
            }
            MH_RemoveHook(target);
            return false;
        }
        return true;
    }
};

// ---------- globals ----------
static Hooker g_hooker; // constructed at load; hooks installed in a worker thread

// Global anchor: reported ticks = g_QpcAnchorTicks + fakeRelativeTicks
static std::atomic<LONGLONG> g_QpcAnchorTicks{ 0 };   // real_now_ticks - fake_rel_now_ticks
static std::atomic<bool>     g_AnchorReady{ false };
// Local-time anchor: reported_utc_ticks = g_LocalAnchorTicks100ns + fake_utc_ticks
static std::atomic<LONGLONG> g_LocalAnchorTicks100ns{ 0 }; // real_utc_ticks - fake_utc_ticks
static std::atomic<bool>     g_LocalAnchorReady{ false };
// UTC anchor: reported_utc_ticks = g_UtcAnchorTicks100ns + fake_utc_ticks
static std::atomic<LONGLONG> g_UtcAnchorTicks100ns{ 0 };
static std::atomic<bool>     g_UtcAnchorReady{ false };
// SystemTimes anchor: fake cumulative CPU ticks
static std::atomic<unsigned long long> g_SystemTimesIdleBase{ 0 };
static std::atomic<unsigned long long> g_SystemTimesKernelBase{ 0 };
static std::atomic<unsigned long long> g_SystemTimesUserBase{ 0 };
static std::atomic<long long>          g_SystemTimesFakeTickBase{ 0 };
static std::atomic<bool>               g_SystemTimesAnchorReady{ false };
// Interrupt time anchor: reported = g_InterruptAnchorTicks100ns + fake_ticks
static std::atomic<long long> g_InterruptAnchorTicks100ns{ 0 };
static std::atomic<bool>      g_InterruptAnchorReady{ false };

static void computeSystemTimesAnchor();


// Trampoline helper for QPC (always calls the ORIGINAL API if available)
static BOOL WINAPI InternalQueryPerformanceCounter(/*out*/ LARGE_INTEGER* lpPerformanceCount)
{
    auto OrigQPC = g_hooker.getOriginal<BOOL(WINAPI*)(LARGE_INTEGER*)>("QueryPerformanceCounter");
    if (OrigQPC) return OrigQPC(lpPerformanceCount);
    return QueryPerformanceCounter(lpPerformanceCount);
}

// ---------- FakeTime: scales elapsed time; uses original QPC via InternalQueryPerformanceCounter ----------
class FakeTime {
public:
    explicit FakeTime(double speed = kDefaultSpeedFactor, double baseFake = 0.0)
        : speedFactor(speed), baseFakeTime(baseFake)
    {
        const double invF = invFrequency();
        if (invF == 0.0) throw std::runtime_error("QueryPerformanceFrequency failed");

        LARGE_INTEGER c{};
        if (!InternalQueryPerformanceCounter(&c))
            throw std::runtime_error("QueryPerformanceCounter failed");
        baseCounter = c.QuadPart;
    }

    ~FakeTime() = default;

    // Current fake time in seconds (monotonic, scaled)
    double GetFakeTimeSeconds() const noexcept {
        LARGE_INTEGER c{};
        if (!InternalQueryPerformanceCounter(&c)) return baseFakeTime; // freeze on failure
        const long long dticks = c.QuadPart - baseCounter;
        const double seconds = dticks * invFrequency(); // dticks / freq
        return baseFakeTime + seconds * speedFactor;
    }

    // Re-anchors so the reported QPC remains continuous at the instant of change
    void SetSpeedFactor(double f) noexcept {
        if (f == speedFactor) return;

        // If anchor not ready, just set and bail
        if (!g_AnchorReady.load(std::memory_order_acquire)) {
            speedFactor = f;
            return;
        }

        LARGE_INTEGER now{};
        if (!InternalQueryPerformanceCounter(&now)) { speedFactor = f; return; }
        const LONGLONG nowTicks = now.QuadPart;
        const LONGLONG dticks = nowTicks - baseCounter;

        const double      invF = invFrequency();
        if (invF == 0.0) { speedFactor = f; return; }
        const long double freq = 1.0L / invF; // ticks per second
        const long double baseFT = static_cast<long double>(baseFakeTime) * freq;

        // Old and new fake-relative ticks at the same "now"
        const long double oldRelLD = baseFT + static_cast<long double>(dticks) * static_cast<long double>(speedFactor);
        const long double newRelLD = baseFT + static_cast<long double>(dticks) * static_cast<long double>(f);

        const LONGLONG oldRel = static_cast<LONGLONG>(llround(oldRelLD));
        const LONGLONG newRel = static_cast<LONGLONG>(llround(newRelLD));

        // Keep reported QPC continuous
        const LONGLONG oldAnchor = g_QpcAnchorTicks.load(std::memory_order_relaxed);
        const LONGLONG reportedNow = oldAnchor + oldRel;
        const LONGLONG newAnchor = reportedNow - newRel;

        g_QpcAnchorTicks.store(newAnchor, std::memory_order_release);
        speedFactor = f;
    }

    // Reset baseline to "now" and optionally set a new fake base time (seconds).
    // Re-anchors to keep reported QPC continuous.
    void Reset(double newBaseFake = 0.0) {
        LARGE_INTEGER now{};
        if (!InternalQueryPerformanceCounter(&now)) return;

        const double invF = invFrequency();
        if (invF == 0.0) return;
        const long double freq = 1.0L / invF;

        // What are we currently reporting?
        const long double oldRelLD = static_cast<long double>(GetFakeTimeSeconds()) * freq; // seconds * freq
        const LONGLONG    oldRel = static_cast<LONGLONG>(llround(oldRelLD));
        const LONGLONG    oldAnchor = g_QpcAnchorTicks.load(std::memory_order_relaxed);
        const LONGLONG    reported = oldAnchor + oldRel;

        // Install new baseline
        baseCounter = now.QuadPart;
        baseFakeTime = newBaseFake;

        // New fake relative ticks at "now" (dt=0)
        const LONGLONG newRel = static_cast<LONGLONG>(llround(static_cast<long double>(newBaseFake) * freq));

        // Re-anchor to keep continuity
        const LONGLONG newAnchor = reported - newRel;
        g_QpcAnchorTicks.store(newAnchor, std::memory_order_release);
        g_AnchorReady.store(true, std::memory_order_release);
    }

    // Cached 1/frequency (thread-safe init)
    static double invFrequency() {
        static double cached = [] {
            LARGE_INTEGER f{};
            if (!QueryPerformanceFrequency(&f) || f.QuadPart <= 0) return 0.0;
            return 1.0 / static_cast<double>(f.QuadPart);
        }();
        return cached;
    }

    double GetSpeedFactor() const noexcept { return speedFactor; }

private:
    // State
    long long baseCounter = 0;   // QPC ticks at construction/reset
    double    speedFactor = kDefaultSpeedFactor;
    double    baseFakeTime = 0.0;
};

static FakeTime g_fakeTime; // constructed after globals

static bool TryGetFakeQpcTicks(LONGLONG& outTicks)
{
    if (!g_AnchorReady.load(std::memory_order_acquire)) return false;

    const double invF = FakeTime::invFrequency();
    if (invF == 0.0) return false;

    const long double freq = 1.0L / invF;
    const long double fakeSecondsLD = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const LONGLONG fakeRelTicks = static_cast<LONGLONG>(llround(fakeSecondsLD * freq));

    outTicks = g_QpcAnchorTicks.load(std::memory_order_relaxed) + fakeRelTicks;
    return true;
}

static bool TryGetFakeInterruptTicks(ULONGLONG& outTicks)
{
    if (!g_InterruptAnchorReady.load(std::memory_order_acquire)) return false;

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSeconds = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicks = static_cast<long long>(llround(fakeSeconds * TICKS_PER_SEC));
    const long long anchor = g_InterruptAnchorTicks100ns.load(std::memory_order_acquire);
    long long reported = anchor + fakeTicks;
    if (reported < 0) reported = 0;

    outTicks = static_cast<ULONGLONG>(reported);
    return true;
}

static std::atomic<DWORD> g_workerThreadId{ 0 };

static std::string FormatSpeedLabel(double speed)
{
    char buffer[32];
    std::snprintf(buffer, sizeof(buffer), "%.1fx", speed);
    return std::string(buffer);
}

#if TARGET == TARGET_VALHALLA
namespace {
void ValhallaTscOnSpeedChange(double newSpeed);
}
#endif

static void ShowSpeedFeedback(double speed)
{
    const std::string label = FormatSpeedLabel(speed);
    blinkNotification(label);
    //log_message(std::string("Speed factor set to ") + label + "\n");
}

static void ApplySpeedDelta(double delta)
{
    double current = g_fakeTime.GetSpeedFactor();
    double desired = current + delta;
    if (desired < kMinSpeedFactor) {
        desired = kMinSpeedFactor;
    }
    g_fakeTime.SetSpeedFactor(desired);
#if TARGET == TARGET_VALHALLA
    ValhallaTscOnSpeedChange(desired);
#endif
    ShowSpeedFeedback(desired);
}

// ---------- Example extra hook ----------
static BOOL WINAPI HookForBeep(DWORD freq, DWORD duration)
{
    DWORD newFreq = freq + 888;
    DWORD newDur = duration + 50;
    auto OrigBeep = g_hooker.getOriginal<decltype(&Beep)>("Beep");
    if (!OrigBeep) return FALSE;
    return OrigBeep(newFreq, newDur);
}

// ---------- QPC detour: anchored fake counter ----------
static BOOL WINAPI HookForQueryPerformanceCounter(/*out*/ LARGE_INTEGER* lpPerformanceCount)
{
    if (!lpPerformanceCount) { SetLastError(ERROR_INVALID_PARAMETER); return FALSE; }

    LONGLONG fakeTicks = 0;
    if (TryGetFakeQpcTicks(fakeTicks)) {
        lpPerformanceCount->QuadPart = fakeTicks;
        return TRUE;
    }

    return InternalQueryPerformanceCounter(lpPerformanceCount);
}

#if TARGET == TARGET_VALHALLA
// ---------- Valhalla: internal RDTSC helper hook ----------
// CheatEngine reference:
//   ACValhalla.exe+6F1660:
//     rdtsc
//     shl rdx,20h
//     or  rax,rdx
//     ret
// We hook the start of that helper to return a timestamp scaled by the current speed factor.
namespace {
using ValhallaRdtscHelperFn = unsigned long long(*)();
[[maybe_unused]] static ValhallaRdtscHelperFn g_OrigValhallaRdtscHelper = nullptr;

static std::atomic<unsigned long long> g_valhallaTscRealBase{ 0 };
static std::atomic<unsigned long long> g_valhallaTscFakeBase{ 0 };
static std::atomic<double> g_valhallaTscSpeed{ 1.0 };
static std::atomic<bool> g_valhallaTscReady{ false };
static std::mutex g_valhallaTscMutex;

static unsigned long long SaturatingAddU64(unsigned long long a, unsigned long long b)
{
    const unsigned long long limit = std::numeric_limits<unsigned long long>::max() - a;
    return a + (b > limit ? limit : b);
}

static unsigned long long SaturatingScaleU64(unsigned long long delta, double speed)
{
    if (!std::isfinite(speed) || speed <= 0.0) return 0ULL;

    const long double scaled = static_cast<long double>(delta) * static_cast<long double>(speed);
    if (!(scaled > 0.0L)) return 0ULL;

    constexpr long double kU64Max =
        static_cast<long double>(std::numeric_limits<unsigned long long>::max());
    if (scaled >= kU64Max) return std::numeric_limits<unsigned long long>::max();

    return static_cast<unsigned long long>(scaled + 0.5L);
}

static unsigned long long ValhallaTscAdjusted(unsigned long long realTsc, double speed)
{
    const unsigned long long baseReal = g_valhallaTscRealBase.load(std::memory_order_relaxed);
    const unsigned long long baseFake = g_valhallaTscFakeBase.load(std::memory_order_relaxed);

    const unsigned long long delta = realTsc - baseReal;
    const unsigned long long scaledDelta = SaturatingScaleU64(delta, speed);
    return SaturatingAddU64(baseFake, scaledDelta);
}

static void ValhallaTscEnsureReady(unsigned long long realTscNow, double speedNow)
{
    if (g_valhallaTscReady.load(std::memory_order_acquire)) return;
    std::lock_guard<std::mutex> lock(g_valhallaTscMutex);
    if (g_valhallaTscReady.load(std::memory_order_relaxed)) return;
    g_valhallaTscRealBase.store(realTscNow, std::memory_order_relaxed);
    g_valhallaTscFakeBase.store(realTscNow, std::memory_order_relaxed);
    g_valhallaTscSpeed.store(speedNow, std::memory_order_relaxed);
    g_valhallaTscReady.store(true, std::memory_order_release);
}

static void ValhallaTscOnSpeedChange(double newSpeed)
{
    const unsigned long long now = __rdtsc();
    ValhallaTscEnsureReady(now, newSpeed);

    std::lock_guard<std::mutex> lock(g_valhallaTscMutex);
    const double oldSpeed = g_valhallaTscSpeed.load(std::memory_order_relaxed);

    if (std::fabs(newSpeed - oldSpeed) < 1e-12) return;

    const unsigned long long currentOut = ValhallaTscAdjusted(now, oldSpeed);
    g_valhallaTscFakeBase.store(currentOut, std::memory_order_relaxed);
    g_valhallaTscRealBase.store(now, std::memory_order_relaxed);
    g_valhallaTscSpeed.store(newSpeed, std::memory_order_relaxed);
}

static unsigned long long WINAPI HookForValhallaRdtscHelper()
{
    const unsigned long long now = __rdtsc();
    const double speed = g_valhallaTscSpeed.load(std::memory_order_relaxed);
    ValhallaTscEnsureReady(now, speed);
    return ValhallaTscAdjusted(now, speed);
}

static bool GetTextSectionView(HMODULE module, const unsigned char*& outBase, size_t& outSize)
{
    if (!module) return false;
    const auto* base = reinterpret_cast<const unsigned char*>(module);
    const auto* dos = reinterpret_cast<const IMAGE_DOS_HEADER*>(base);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE) return false;

    const auto* nt = reinterpret_cast<const IMAGE_NT_HEADERS*>(base + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE) return false;

    const IMAGE_SECTION_HEADER* sec = IMAGE_FIRST_SECTION(nt);
    for (unsigned i = 0; i < nt->FileHeader.NumberOfSections; ++i, ++sec) {
        if (std::memcmp(sec->Name, ".text", 5) == 0) {
            outBase = base + sec->VirtualAddress;
            outSize = static_cast<size_t>(std::max<DWORD>(sec->Misc.VirtualSize, sec->SizeOfRawData));
            return true;
        }
    }

    outBase = base;
    outSize = static_cast<size_t>(nt->OptionalHeader.SizeOfImage);
    return true;
}

static bool GetImageSize(HMODULE module, size_t& outSize)
{
    outSize = 0;
    if (!module) return false;
    const auto* base = reinterpret_cast<const unsigned char*>(module);
    const auto* dos = reinterpret_cast<const IMAGE_DOS_HEADER*>(base);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE) return false;
    const auto* nt = reinterpret_cast<const IMAGE_NT_HEADERS*>(base + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE) return false;
    outSize = static_cast<size_t>(nt->OptionalHeader.SizeOfImage);
    return outSize != 0;
}

static std::string HexBytes(const unsigned char* p, size_t len)
{
    static constexpr char kHex[] = "0123456789ABCDEF";
    std::string out;
    out.reserve(len * 2);
    for (size_t i = 0; i < len; ++i) {
        const unsigned char b = p[i];
        out.push_back(kHex[b >> 4]);
        out.push_back(kHex[b & 0x0F]);
    }
    return out;
}

static void* FindValhallaRdtscHelperAddress(HMODULE module)
{
    size_t imageSize = 0;
    if (!GetImageSize(module, imageSize)) return nullptr;
    const auto* imageBase = reinterpret_cast<const unsigned char*>(module);

    const auto* dos = reinterpret_cast<const IMAGE_DOS_HEADER*>(imageBase);
    if (dos->e_magic != IMAGE_DOS_SIGNATURE) return nullptr;
    const auto* nt = reinterpret_cast<const IMAGE_NT_HEADERS*>(imageBase + dos->e_lfanew);
    if (nt->Signature != IMAGE_NT_SIGNATURE) return nullptr;

    // Signature variants for combining EDX:EAX from RDTSC into a single 64-bit value:
    //   rdtsc; shl rdx,20h; or/add rax,rdx; ret
    static constexpr unsigned char kHead[] = {
        0x0F, 0x31,                   // rdtsc
        0x48, 0xC1, 0xE2, 0x20        // shl rdx, 20h
    };
    static constexpr unsigned char kMergeOr1[] = { 0x48, 0x0B, 0xC2 };
    static constexpr unsigned char kMergeOr2[] = { 0x48, 0x09, 0xD0 };
    static constexpr unsigned char kMergeAdd1[] = { 0x48, 0x03, 0xC2 };
    static constexpr unsigned char kMergeAdd2[] = { 0x48, 0x01, 0xD0 };
    static constexpr unsigned char kAfter[] = {
        0x48, 0x89, 0x5C, 0x24, 0x08, // mov [rsp+08], rbx
        0x48, 0x89, 0x74, 0x24, 0x10, // mov [rsp+10], rsi
        0x57,                         // push rdi
        0x48, 0x83, 0xEC              // sub rsp, ?? (next byte varies)
    };

    const auto matchHead = [&](const unsigned char* p, const unsigned char* regionEnd, size_t& outPad, bool& outAfterMatch) -> bool {
        outPad = 0;
        outAfterMatch = false;

        const size_t remaining = static_cast<size_t>(regionEnd - p);
        if (remaining < (sizeof(kHead) + 3 + 1)) return false;
        if (std::memcmp(p, kHead, sizeof(kHead)) != 0) return false;

        const unsigned char* merge = p + sizeof(kHead);
        const bool okMerge =
            (std::memcmp(merge, kMergeOr1, sizeof(kMergeOr1)) == 0) ||
            (std::memcmp(merge, kMergeOr2, sizeof(kMergeOr2)) == 0) ||
            (std::memcmp(merge, kMergeAdd1, sizeof(kMergeAdd1)) == 0) ||
            (std::memcmp(merge, kMergeAdd2, sizeof(kMergeAdd2)) == 0);
        if (!okMerge) return false;

        const unsigned char* retp = merge + 3;
        if (*retp != 0xC3) return false;

        const unsigned char* q = retp + 1;
        while (outPad < 64 && q + outPad < regionEnd && q[outPad] == 0xCC) ++outPad;
        q += outPad;

        if (static_cast<size_t>(regionEnd - q) >= sizeof(kAfter)) {
            outAfterMatch = (std::memcmp(q, kAfter, sizeof(kAfter)) == 0);
        }
        return true;
    };

    // Fast path: known offset for the version referenced in the user's CheatEngine script.
    constexpr size_t kKnownOffset = 0x6F1660;
    const unsigned char* candidate = (kKnownOffset < imageSize) ? (imageBase + kKnownOffset) : nullptr;

    const unsigned char* best = nullptr;
    int bestScore = -1;
    size_t headHits = 0;

    const auto considerRegion = [&](const unsigned char* regionBase, size_t regionSize) {
        if (!regionBase || regionSize < (sizeof(kHead) + 3 + 1)) return;
        const unsigned char* regionEnd = regionBase + regionSize;

        if (candidate && candidate >= regionBase && candidate + (sizeof(kHead) + 3 + 1) <= regionEnd) {
            size_t pad = 0;
            bool afterMatch = false;
            if (matchHead(candidate, regionEnd, pad, afterMatch)) {
                best = candidate;
                bestScore = 2000;
                headHits += 1;
                return;
            }
        }

        for (size_t i = 0; i + (sizeof(kHead) + 3 + 1) <= regionSize; ++i) {
            const unsigned char* p = regionBase + i;
            size_t pad = 0;
            bool afterMatch = false;
            if (!matchHead(p, regionEnd, pad, afterMatch)) continue;
            ++headHits;

            int score = 0;
            if (candidate && p == candidate) score += 1000;
            if (pad >= 8) score += 100;
            else if (pad >= 1) score += 25;
            if (afterMatch) score += 50;

            if (score > bestScore) {
                bestScore = score;
                best = p;
            }
        }
    };

    const IMAGE_SECTION_HEADER* sec = IMAGE_FIRST_SECTION(nt);
    for (unsigned i = 0; i < nt->FileHeader.NumberOfSections; ++i, ++sec) {
        if ((sec->Characteristics & IMAGE_SCN_MEM_EXECUTE) == 0) continue;
        const size_t secSize = static_cast<size_t>(std::max<DWORD>(sec->Misc.VirtualSize, sec->SizeOfRawData));
        if (secSize == 0) continue;
        const size_t secRva = static_cast<size_t>(sec->VirtualAddress);
        if (secRva >= imageSize) continue;
        const size_t cappedSize = (std::min)(secSize, imageSize - secRva);
        considerRegion(imageBase + secRva, cappedSize);
        if (best == candidate && bestScore >= 2000) break;
    }

    if (!best) {
        log_message("Valhalla scan: no RDTSC helper matches found in executable sections\n");
        return nullptr;
    }

    const auto off = static_cast<unsigned long long>(best - imageBase);
    if (!candidate || best != candidate || headHits > 1) {
        char msg[160];
        std::snprintf(
            msg,
            sizeof(msg),
            "Valhalla scan: %llu candidate(s), selected +0x%llX\n",
            static_cast<unsigned long long>(headHits),
            off);
        log_message(msg);
    }

    return const_cast<unsigned char*>(best);
}

static bool InstallValhallaRdtscHelperHook()
{
    HMODULE exe = GetModuleHandleW(nullptr);
    if (!exe) {
			log_message("GetModuleHandleW() failed\n");
        return false;
    }

    void* target = FindValhallaRdtscHelperAddress(exe);
    if (!target) {
			log_message("FindValhallaRdtscHelperAddress(exe) failed\n");
            size_t imageSize = 0;
            if (GetImageSize(exe, imageSize)) {
                char hdr[128];
                std::snprintf(hdr, sizeof(hdr), "Valhalla scan: image size 0x%llX\n", static_cast<unsigned long long>(imageSize));
                log_message(hdr);
                constexpr size_t kKnownOffset = 0x6F1660;
                if (kKnownOffset + 32 <= imageSize) {
                    const auto* base = reinterpret_cast<const unsigned char*>(exe);
                    log_message(std::string("Valhalla scan: bytes at +0x6F1660: ") + HexBytes(base + kKnownOffset, 32) + "\n");
                }
            }
        return false;
    }

    if (!g_hooker.createHookAtAddress("ValhallaRdtscHelper", target, (void*)&HookForValhallaRdtscHelper)) {
			log_message("Failed to create hook for ValhallaRdtscHelper\n");
        return false;
    }

    g_OrigValhallaRdtscHelper = g_hooker.getOriginal<ValhallaRdtscHelperFn>("ValhallaRdtscHelper");
    ValhallaTscOnSpeedChange(g_fakeTime.GetSpeedFactor());

    const auto offset = static_cast<unsigned long long>(
        reinterpret_cast<const unsigned char*>(target) - reinterpret_cast<const unsigned char*>(exe));
    char buf[160];
    std::snprintf(
        buf,
        sizeof(buf),
        "Valhalla RDTSC helper hooked at %p (+0x%llX), synced to speed factor\n",
        target,
        offset);
    log_message(buf);
    return true;
}
} // namespace
#endif

static NTSTATUS NTAPI HookForNtQueryPerformanceCounter(PLARGE_INTEGER PerformanceCounter, PLARGE_INTEGER PerformanceFrequency)
{
    auto OrigNtQueryPerformanceCounter = g_hooker.getOriginal<NtQueryPerformanceCounterFn>("NtQueryPerformanceCounter");
    if (!PerformanceCounter) return kStatusInvalidParameter;

    LONGLONG fakeTicks = 0;
    if (TryGetFakeQpcTicks(fakeTicks)) {
        PerformanceCounter->QuadPart = fakeTicks;
        if (PerformanceFrequency) {
            LARGE_INTEGER freq{};
            if (QueryPerformanceFrequency(&freq)) {
                *PerformanceFrequency = freq;
            } else {
                PerformanceFrequency->QuadPart = 0;
            }
        }
        return kStatusSuccess;
    }

    if (OrigNtQueryPerformanceCounter) {
        return OrigNtQueryPerformanceCounter(PerformanceCounter, PerformanceFrequency);
    }

    if (!InternalQueryPerformanceCounter(PerformanceCounter)) {
        return kStatusUnsuccessful;
    }

    if (PerformanceFrequency) {
        LARGE_INTEGER freq{};
        if (QueryPerformanceFrequency(&freq)) {
            *PerformanceFrequency = freq;
        } else {
            PerformanceFrequency->QuadPart = 0;
        }
    }

    return kStatusSuccess;
}
static VOID WINAPI HookForGetLocalTime(LPSYSTEMTIME lpSystemTime)
{
    // Validate output
    if (!lpSystemTime) return;

    // Before anchor is ready, pass-through to original
    auto OrigGetLocalTime = g_hooker.getOriginal<decltype(&GetLocalTime)>("GetLocalTime");
    if (!g_LocalAnchorReady.load(std::memory_order_acquire) || !OrigGetLocalTime) {
        if (OrigGetLocalTime) OrigGetLocalTime(lpSystemTime);
        return;
    }

    // Compute: reportedUtcTicks = localAnchor + fakeTicks(now)
    constexpr long double TICKS_PER_SEC = 10000000.0L;

    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long   fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long anchor = g_LocalAnchorTicks100ns.load(std::memory_order_acquire);
    const unsigned long long reportedUtcTicks =
        static_cast<unsigned long long>(anchor + fakeTicksNow);

    // UTC FILETIME from ticks
    FILETIME ftUtc{};
    ULARGE_INTEGER uli;
    uli.QuadPart = reportedUtcTicks;
    ftUtc.dwLowDateTime = uli.LowPart;
    ftUtc.dwHighDateTime = uli.HighPart;

    // Convert UTC -> SYSTEMTIME(UTC)
    SYSTEMTIME stUtc{};
    if (!FileTimeToSystemTime(&ftUtc, &stUtc)) {
        // Fallback to original on failure
        OrigGetLocalTime(lpSystemTime);
        return;
    }

    // Convert SYSTEMTIME(UTC) -> SYSTEMTIME(Local)
    SYSTEMTIME stLocal{};
    if (!SystemTimeToTzSpecificLocalTime(nullptr, &stUtc, &stLocal)) {
        OrigGetLocalTime(lpSystemTime);
        return;
    }

    *lpSystemTime = stLocal;
}

static VOID WINAPI HookForGetSystemTime(LPSYSTEMTIME lpSystemTime)
{
    if (!lpSystemTime) return;

    auto OrigGetSystemTime = g_hooker.getOriginal<decltype(&GetSystemTime)>("GetSystemTime");
    if (!g_UtcAnchorReady.load(std::memory_order_acquire) || !OrigGetSystemTime) {
        if (OrigGetSystemTime) OrigGetSystemTime(lpSystemTime);
        return;
    }

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long anchor = g_UtcAnchorTicks100ns.load(std::memory_order_acquire);
    const unsigned long long reportedUtcTicks =
        static_cast<unsigned long long>(anchor + fakeTicksNow);

    FILETIME ftUtc{};
    ULARGE_INTEGER uli;
    uli.QuadPart = reportedUtcTicks;
    ftUtc.dwLowDateTime = uli.LowPart;
    ftUtc.dwHighDateTime = uli.HighPart;

    if (!FileTimeToSystemTime(&ftUtc, lpSystemTime)) {
        OrigGetSystemTime(lpSystemTime);
    }
}

static VOID WINAPI HookForGetSystemTimeAsFileTime(LPFILETIME lpSystemTimeAsFileTime)
{
    if (!lpSystemTimeAsFileTime) return;

    auto OrigGetSystemTimeAsFileTime = g_hooker.getOriginal<decltype(&GetSystemTimeAsFileTime)>("GetSystemTimeAsFileTime");
    if (!g_UtcAnchorReady.load(std::memory_order_acquire) || !OrigGetSystemTimeAsFileTime) {
        if (OrigGetSystemTimeAsFileTime) OrigGetSystemTimeAsFileTime(lpSystemTimeAsFileTime);
        return;
    }

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long anchor = g_UtcAnchorTicks100ns.load(std::memory_order_acquire);
    const long long reportedUtcTicks = anchor + fakeTicksNow;
    if (reportedUtcTicks < 0) {
        OrigGetSystemTimeAsFileTime(lpSystemTimeAsFileTime);
        return;
    }

    ULARGE_INTEGER uli;
    uli.QuadPart = static_cast<unsigned long long>(reportedUtcTicks);
    lpSystemTimeAsFileTime->dwLowDateTime = uli.LowPart;
    lpSystemTimeAsFileTime->dwHighDateTime = uli.HighPart;
}

static BOOL WINAPI HookForGetSystemTimes(LPFILETIME lpIdleTime, LPFILETIME lpKernelTime, LPFILETIME lpUserTime)
{
    auto OrigGetSystemTimes = g_hooker.getOriginal<decltype(&GetSystemTimes)>("GetSystemTimes");
    if (!g_SystemTimesAnchorReady.load(std::memory_order_acquire) || !OrigGetSystemTimes) {
        if (OrigGetSystemTimes) {
            BOOL result = OrigGetSystemTimes(lpIdleTime, lpKernelTime, lpUserTime);
            if (result) computeSystemTimesAnchor();
            return result;
        }
        return FALSE;
    }

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));
    const long long baseFakeTicks = g_SystemTimesFakeTickBase.load(std::memory_order_acquire);
    const unsigned long long delta =
        (fakeTicksNow > baseFakeTicks) ? static_cast<unsigned long long>(fakeTicksNow - baseFakeTicks) : 0ULL;

    const auto saturatingAdd = [](unsigned long long base, unsigned long long add) -> unsigned long long {
        const unsigned long long limit = std::numeric_limits<unsigned long long>::max() - base;
        return base + (add > limit ? limit : add);
    };

    const unsigned long long idleBase = g_SystemTimesIdleBase.load(std::memory_order_relaxed);
    const unsigned long long kernelBase = g_SystemTimesKernelBase.load(std::memory_order_relaxed);
    const unsigned long long userBase = g_SystemTimesUserBase.load(std::memory_order_relaxed);

    const unsigned long long fakeIdle = saturatingAdd(idleBase, delta);

    unsigned long long doubledDelta;
    if (delta > std::numeric_limits<unsigned long long>::max() / 2ULL) {
        doubledDelta = std::numeric_limits<unsigned long long>::max();
    } else {
        doubledDelta = delta * 2ULL;
    }
    const unsigned long long fakeKernel = saturatingAdd(kernelBase, doubledDelta);

    const unsigned long long userIncrement = delta / 3ULL + (delta % 3ULL);
    unsigned long long fakeUser = saturatingAdd(userBase, userIncrement);

    unsigned long long kernelOut = fakeKernel;
    if (kernelOut < fakeIdle) {
        // Preserve kernel >= idle expectation
        kernelOut = fakeIdle;
        fakeUser = saturatingAdd(fakeUser, fakeIdle - fakeKernel);
    }

    if (lpIdleTime) {
        ULARGE_INTEGER uli;
        uli.QuadPart = fakeIdle;
        lpIdleTime->dwLowDateTime = uli.LowPart;
        lpIdleTime->dwHighDateTime = uli.HighPart;
    }
    if (lpKernelTime) {
        ULARGE_INTEGER uli;
        uli.QuadPart = kernelOut;
        lpKernelTime->dwLowDateTime = uli.LowPart;
        lpKernelTime->dwHighDateTime = uli.HighPart;
    }
    if (lpUserTime) {
        ULARGE_INTEGER uli;
        uli.QuadPart = fakeUser;
        lpUserTime->dwLowDateTime = uli.LowPart;
        lpUserTime->dwHighDateTime = uli.HighPart;
    }
    return TRUE;
}

static DWORD WINAPI HookForGetTickCount()
{
    auto OrigGetTickCount = g_hooker.getOriginal<decltype(&GetTickCount)>("GetTickCount");
    if (!g_AnchorReady.load(std::memory_order_acquire) || !OrigGetTickCount) {
        return OrigGetTickCount ? OrigGetTickCount() : 0;
    }

    constexpr long double MSEC_PER_SEC = 1000.0L;
    const long double fakeSeconds = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long double fakeMillisLD = fakeSeconds * MSEC_PER_SEC;
    constexpr long double WRAP = static_cast<long double>(std::numeric_limits<DWORD>::max()) + 1.0L;
    long double modMillis = std::fmod(fakeMillisLD, WRAP);
    if (!std::isfinite(modMillis)) {
        modMillis = WRAP - 1.0L;
    }
    if (modMillis < 0.0L) {
        modMillis += WRAP;
        if (modMillis < 0.0L) {
            modMillis = WRAP - 1.0L;
        }
    }
    return static_cast<DWORD>(modMillis);
}

static ULONGLONG WINAPI HookForGetTickCount64()
{
    auto OrigGetTickCount64 = g_hooker.getOriginal<decltype(&GetTickCount64)>("GetTickCount64");
    if (!g_AnchorReady.load(std::memory_order_acquire) || !OrigGetTickCount64) {
        return OrigGetTickCount64 ? OrigGetTickCount64() : 0ULL;
    }

    constexpr long double MSEC_PER_SEC = 1000.0L;
    const long double fakeSeconds = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long double fakeMillisLD = fakeSeconds * MSEC_PER_SEC;
    if (!std::isfinite(fakeMillisLD)) {
        return OrigGetTickCount64();
    }
    if (fakeMillisLD <= 0.0L) {
        return OrigGetTickCount64();
    }

    constexpr long double U64_MAX_LD = static_cast<long double>(std::numeric_limits<ULONGLONG>::max());
    const long double clamped = fakeMillisLD > U64_MAX_LD ? U64_MAX_LD : fakeMillisLD;
    return static_cast<ULONGLONG>(clamped);
}

static VOID WINAPI HookForQueryInterruptTime(PULONGLONG lpInterruptTime)
{
    auto OrigQueryInterruptTime = g_hooker.getOriginal<decltype(&QueryInterruptTime)>("QueryInterruptTime");
    if (!lpInterruptTime) return;

    ULONGLONG fakeTicks = 0;
    if (TryGetFakeInterruptTicks(fakeTicks)) {
        *lpInterruptTime = fakeTicks;
        return;
    }

    if (OrigQueryInterruptTime) {
        OrigQueryInterruptTime(lpInterruptTime);
    } else {
        *lpInterruptTime = 0;
    }
}

static VOID WINAPI HookForQueryInterruptTimePrecise(PULONGLONG lpInterruptTimePrecise)
{
    auto OrigQueryInterruptTimePrecise = g_hooker.getOriginal<QueryInterruptTimePreciseFn>("QueryInterruptTimePrecise");
    if (!lpInterruptTimePrecise) return;

    ULONGLONG fakeTicks = 0;
    if (TryGetFakeInterruptTicks(fakeTicks)) {
        *lpInterruptTimePrecise = fakeTicks;
        return;
    }

    if (OrigQueryInterruptTimePrecise) {
        OrigQueryInterruptTimePrecise(lpInterruptTimePrecise);
    } else {
        *lpInterruptTimePrecise = 0;
    }
}

static BOOL WINAPI HookForQueryUnbiasedInterruptTime(PULONGLONG lpUnbiasedTime)
{
    auto OrigQueryUnbiasedInterruptTime = g_hooker.getOriginal<QueryUnbiasedInterruptTimeFn>("QueryUnbiasedInterruptTime");
    if (!lpUnbiasedTime) {
        SetLastError(ERROR_INVALID_PARAMETER);
        return FALSE;
    }

    ULONGLONG fakeTicks = 0;
    if (TryGetFakeInterruptTicks(fakeTicks)) {
        *lpUnbiasedTime = fakeTicks;
        return TRUE;
    }

    if (OrigQueryUnbiasedInterruptTime) {
        return OrigQueryUnbiasedInterruptTime(lpUnbiasedTime);
    }

    *lpUnbiasedTime = 0;
    return TRUE;
}

static VOID WINAPI HookForQueryUnbiasedInterruptTimePrecise(PULONGLONG lpUnbiasedInterruptTimePrecise)
{
    auto OrigQueryUnbiasedInterruptTimePrecise = g_hooker.getOriginal<QueryUnbiasedInterruptTimePreciseFn>("QueryUnbiasedInterruptTimePrecise");
    if (!lpUnbiasedInterruptTimePrecise) return;

    ULONGLONG fakeTicks = 0;
    if (TryGetFakeInterruptTicks(fakeTicks)) {
        *lpUnbiasedInterruptTimePrecise = fakeTicks;
        return;
    }

    if (OrigQueryUnbiasedInterruptTimePrecise) {
        OrigQueryUnbiasedInterruptTimePrecise(lpUnbiasedInterruptTimePrecise);
    } else {
        *lpUnbiasedInterruptTimePrecise = 0;
    }
}

using NtQuerySystemTime_t = NTSTATUS(NTAPI*)(PLARGE_INTEGER);
static NTSTATUS NTAPI HookForNtQuerySystemTime(PLARGE_INTEGER SystemTime)
{
    auto OrigNt = g_hooker.getOriginal<NtQuerySystemTime_t>("NtQuerySystemTime");
    auto OrigGetSystemTimeAsFileTime = g_hooker.getOriginal<decltype(&GetSystemTimeAsFileTime)>("GetSystemTimeAsFileTime");
    auto OrigGetSystemTime = g_hooker.getOriginal<decltype(&GetSystemTime)>("GetSystemTime");
    if (!SystemTime) {
        if (OrigNt) return OrigNt(SystemTime);
        return kStatusInvalidParameter;
    }

    if (!g_UtcAnchorReady.load(std::memory_order_acquire) || !OrigNt) {
        if (OrigNt) return OrigNt(SystemTime);

        ULARGE_INTEGER uli{};
        bool haveReal = false;

        if (OrigGetSystemTimeAsFileTime) {
            FILETIME ft{};
            OrigGetSystemTimeAsFileTime(&ft);
            uli.LowPart = ft.dwLowDateTime;
            uli.HighPart = ft.dwHighDateTime;
            haveReal = true;
        } else if (OrigGetSystemTime) {
            SYSTEMTIME st{};
            OrigGetSystemTime(&st);
            FILETIME ft{};
            if (SystemTimeToFileTime(&st, &ft)) {
                uli.LowPart = ft.dwLowDateTime;
                uli.HighPart = ft.dwHighDateTime;
                haveReal = true;
            }
        }

        if (!haveReal) return kStatusInvalidParameter;

        SystemTime->QuadPart = static_cast<LONGLONG>(uli.QuadPart);
        return kStatusSuccess;
    }

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long anchor = g_UtcAnchorTicks100ns.load(std::memory_order_acquire);
    const long long reportedUtcTicks = anchor + fakeTicksNow;

    SystemTime->QuadPart = reportedUtcTicks;
    return kStatusSuccess;
}

// ---------- Anchor computation (call after QPC hook is installed) ----------
static void computeAnchor()
{
    LARGE_INTEGER realNow{};
    if (!InternalQueryPerformanceCounter(&realNow)) return;

    const double invF = FakeTime::invFrequency();
    if (invF == 0.0) return;
    const long double freq = 1.0L / invF;

    const long double fakeSecondsLD = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const LONGLONG    fakeRelTicks = static_cast<LONGLONG>(llround(fakeSecondsLD * freq));

    const LONGLONG anchor = realNow.QuadPart - fakeRelTicks;
    g_QpcAnchorTicks.store(anchor, std::memory_order_release);
    g_AnchorReady.store(true, std::memory_order_release);
}
// Compute at the moment the GetLocalTime hook is active
static void computeLocalAnchor() {
    // Use original GetLocalTime to get the *real* local time at activation
    auto OrigGetLocalTime = g_hooker.getOriginal<decltype(&GetLocalTime)>("GetLocalTime");
    if (!OrigGetLocalTime) return;

    SYSTEMTIME stLocal{};
    OrigGetLocalTime(&stLocal);

    // Convert that local time to UTC FILETIME ticks
    SYSTEMTIME stUtc{};
    if (!TzSpecificLocalTimeToSystemTime(nullptr, &stLocal, &stUtc)) return;

    FILETIME ftUtc{};
    if (!SystemTimeToFileTime(&stUtc, &ftUtc)) return;

    ULARGE_INTEGER uli;
    uli.LowPart = ftUtc.dwLowDateTime;
    uli.HighPart = ftUtc.dwHighDateTime;

    // fakeSeconds at this instant (monotonic from your FakeTime)
    const double invF = FakeTime::invFrequency();
    if (invF == 0.0) return;

    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long realUtcTicks = static_cast<long long>(uli.QuadPart);

    // Anchor so: reportedUtcTicks(now) = realUtcTicks
    // i.e., anchor = realUtcTicks - fakeTicks(now)
    const long long anchor = realUtcTicks - fakeTicksNow;
    g_LocalAnchorTicks100ns.store(anchor, std::memory_order_release);
    g_LocalAnchorReady.store(true, std::memory_order_release);
}

static void computeUtcAnchor() {
    const double invF = FakeTime::invFrequency();
    if (invF == 0.0) return;

    long long realUtcTicks = 0;
    bool haveTicks = false;

    if (auto OrigNt = g_hooker.getOriginal<NtQuerySystemTime_t>("NtQuerySystemTime")) {
        LARGE_INTEGER li{};
        if (NtSuccess(OrigNt(&li))) {
            realUtcTicks = li.QuadPart;
            haveTicks = true;
        }
    }

    if (!haveTicks) {
        auto OrigGetSystemTime = g_hooker.getOriginal<decltype(&GetSystemTime)>("GetSystemTime");
        if (OrigGetSystemTime) {
            SYSTEMTIME stUtc{};
            OrigGetSystemTime(&stUtc);

            FILETIME ftUtc{};
            if (SystemTimeToFileTime(&stUtc, &ftUtc)) {
                ULARGE_INTEGER uli;
                uli.LowPart = ftUtc.dwLowDateTime;
                uli.HighPart = ftUtc.dwHighDateTime;
                realUtcTicks = static_cast<long long>(uli.QuadPart);
                haveTicks = true;
            }
        }
    }

    if (!haveTicks) {
        auto OrigGetSystemTimeAsFileTime = g_hooker.getOriginal<decltype(&GetSystemTimeAsFileTime)>("GetSystemTimeAsFileTime");
        if (OrigGetSystemTimeAsFileTime) {
            FILETIME ftUtc{};
            OrigGetSystemTimeAsFileTime(&ftUtc);
            ULARGE_INTEGER uli;
            uli.LowPart = ftUtc.dwLowDateTime;
            uli.HighPart = ftUtc.dwHighDateTime;
            realUtcTicks = static_cast<long long>(uli.QuadPart);
            haveTicks = true;
        }
    }

    if (!haveTicks) return;

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    const long long anchor = realUtcTicks - fakeTicksNow;
    g_UtcAnchorTicks100ns.store(anchor, std::memory_order_release);
    g_UtcAnchorReady.store(true, std::memory_order_release);
}

static void computeSystemTimesAnchor() {
    auto OrigGetSystemTimes = g_hooker.getOriginal<decltype(&GetSystemTimes)>("GetSystemTimes");
    if (!OrigGetSystemTimes) return;

    FILETIME idle{}, kernel{}, user{};
    if (!OrigGetSystemTimes(&idle, &kernel, &user)) return;

    ULARGE_INTEGER idleU{}, kernelU{}, userU{};
    idleU.LowPart = idle.dwLowDateTime;
    idleU.HighPart = idle.dwHighDateTime;
    kernelU.LowPart = kernel.dwLowDateTime;
    kernelU.HighPart = kernel.dwHighDateTime;
    userU.LowPart = user.dwLowDateTime;
    userU.HighPart = user.dwHighDateTime;

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSecondsNow = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicksNow = static_cast<long long>(llround(fakeSecondsNow * TICKS_PER_SEC));

    g_SystemTimesIdleBase.store(idleU.QuadPart, std::memory_order_relaxed);
    g_SystemTimesKernelBase.store(kernelU.QuadPart, std::memory_order_relaxed);
    g_SystemTimesUserBase.store(userU.QuadPart, std::memory_order_relaxed);
    g_SystemTimesFakeTickBase.store(fakeTicksNow, std::memory_order_release);
    g_SystemTimesAnchorReady.store(true, std::memory_order_release);
}

static void computeInterruptAnchor() {
    auto OrigQueryInterruptTime = g_hooker.getOriginal<decltype(&QueryInterruptTime)>("QueryInterruptTime");
    auto OrigQueryInterruptTimePrecise = g_hooker.getOriginal<QueryInterruptTimePreciseFn>("QueryInterruptTimePrecise");
    auto OrigQueryUnbiasedInterruptTime = g_hooker.getOriginal<QueryUnbiasedInterruptTimeFn>("QueryUnbiasedInterruptTime");
    auto OrigQueryUnbiasedInterruptTimePrecise = g_hooker.getOriginal<QueryUnbiasedInterruptTimePreciseFn>("QueryUnbiasedInterruptTimePrecise");

    constexpr long double TICKS_PER_SEC = 10000000.0L;
    const long double fakeSeconds = static_cast<long double>(g_fakeTime.GetFakeTimeSeconds());
    const long long fakeTicks = static_cast<long long>(llround(fakeSeconds * TICKS_PER_SEC));

    ULONGLONG realInterruptTicks = 0;
    bool haveTicks = false;
    if (OrigQueryInterruptTime) {
        OrigQueryInterruptTime(&realInterruptTicks);
        haveTicks = true;
    } else if (OrigQueryInterruptTimePrecise) {
        OrigQueryInterruptTimePrecise(&realInterruptTicks);
        haveTicks = true;
    } else if (OrigQueryUnbiasedInterruptTime) {
        if (OrigQueryUnbiasedInterruptTime(&realInterruptTicks)) {
            haveTicks = true;
        }
    } else if (OrigQueryUnbiasedInterruptTimePrecise) {
        OrigQueryUnbiasedInterruptTimePrecise(&realInterruptTicks);
        haveTicks = true;
    }

    if (!haveTicks) return;

    const long long anchor = static_cast<long long>(realInterruptTicks) - fakeTicks;
    g_InterruptAnchorTicks100ns.store(anchor, std::memory_order_release);
    g_InterruptAnchorReady.store(true, std::memory_order_release);
}

// ---------- Hook installation on a worker thread ----------
static bool hookInstall()
{
    bool ok = true;

    if (!g_hooker.createHook("Beep", (void*)&HookForBeep)) {
        log_message("Failed to create hook for Beep\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked Beep\n");
    }

    if (!g_hooker.createHook("QueryPerformanceCounter", (void*)&HookForQueryPerformanceCounter)) {
        log_message("Failed to create hook for QueryPerformanceCounter\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked QueryPerformanceCounter\n");
        computeAnchor(); // continuity at the instant of activation
        log_message("Anchor computed\n");
    }
    if (!g_hooker.createHook(L"ntdll.dll", "NtQueryPerformanceCounter", (void*)&HookForNtQueryPerformanceCounter)) {
        log_message("Failed to create hook for NtQueryPerformanceCounter\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked NtQueryPerformanceCounter\n");
        computeAnchor();
        log_message("Anchor recomputed via NtQueryPerformanceCounter\n");
    }
    if (!g_hooker.createHook("GetLocalTime", (void*)&HookForGetLocalTime)) {
        log_message("Failed to create hook for GetLocalTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetLocalTime\n");
        computeLocalAnchor(); // continuity at activation
        log_message("Local-time anchor computed\n");
    }
    if (!g_hooker.createHook("GetSystemTime", (void*)&HookForGetSystemTime)) {
        log_message("Failed to create hook for GetSystemTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetSystemTime\n");
        computeUtcAnchor();
        log_message("UTC anchor computed\n");
    }
    if (!g_hooker.createHook("GetSystemTimeAsFileTime", (void*)&HookForGetSystemTimeAsFileTime)) {
        log_message("Failed to create hook for GetSystemTimeAsFileTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetSystemTimeAsFileTime\n");
        computeUtcAnchor();
        log_message("UTC anchor computed via GetSystemTimeAsFileTime\n");
    }
    if (!g_hooker.createHook("GetSystemTimes", (void*)&HookForGetSystemTimes)) {
        log_message("Failed to create hook for GetSystemTimes\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetSystemTimes\n");
        computeSystemTimesAnchor();
        log_message("SystemTimes anchor computed\n");
    }
    if (!g_hooker.createHook("GetTickCount", (void*)&HookForGetTickCount)) {
        log_message("Failed to create hook for GetTickCount\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetTickCount\n");
    }
    if (!g_hooker.createHook("GetTickCount64", (void*)&HookForGetTickCount64)) {
        log_message("Failed to create hook for GetTickCount64\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked GetTickCount64\n");
    }
    if (!g_hooker.createHook("QueryInterruptTime", (void*)&HookForQueryInterruptTime)) {
        log_message("Failed to create hook for QueryInterruptTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked QueryInterruptTime\n");
        computeInterruptAnchor();
        log_message("Interrupt-time anchor computed\n");
    }
    if (!g_hooker.createHook("QueryInterruptTimePrecise", (void*)&HookForQueryInterruptTimePrecise)) {
        log_message("Failed to create hook for QueryInterruptTimePrecise\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked QueryInterruptTimePrecise\n");
        computeInterruptAnchor();
        log_message("Interrupt-time anchor computed via QueryInterruptTimePrecise\n");
    }
    if (!g_hooker.createHook("QueryUnbiasedInterruptTime", (void*)&HookForQueryUnbiasedInterruptTime)) {
        log_message("Failed to create hook for QueryUnbiasedInterruptTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked QueryUnbiasedInterruptTime\n");
        computeInterruptAnchor();
        log_message("Interrupt-time anchor computed via QueryUnbiasedInterruptTime\n");
    }
    if (!g_hooker.createHook("QueryUnbiasedInterruptTimePrecise", (void*)&HookForQueryUnbiasedInterruptTimePrecise)) {
        log_message("Failed to create hook for QueryUnbiasedInterruptTimePrecise\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked QueryUnbiasedInterruptTimePrecise\n");
        computeInterruptAnchor();
        log_message("Interrupt-time anchor computed via QueryUnbiasedInterruptTimePrecise\n");
    }
    if (!g_hooker.createHook(L"ntdll.dll", "NtQuerySystemTime", (void*)&HookForNtQuerySystemTime)) {
        log_message("Failed to create hook for NtQuerySystemTime\n");
        ok = false;
    }
    else {
        log_message("Successfully hooked NtQuerySystemTime\n");
        computeUtcAnchor();
        log_message("UTC anchor computed via NtQuerySystemTime\n");
    }

#if TARGET == TARGET_VALHALLA
    if (!InstallValhallaRdtscHelperHook()) {
        log_message("Failed to hook Valhalla RDTSC helper (pattern not found / hook failed)\n");
        ok = false;
    }
#endif

    return ok;
}
static void CreateAndBindConsole()
{
    auto oldTitle = get_main_window_title_utf8();
    // Create a new console window for the process.
    AllocConsole();

    // Optional: give it a title
    SetConsoleTitleW(Utf8ToWide(oldTitle).c_str());
    //SetConsoleTitleW(L"My App Console");

    // Redirect C stdio to the new console
    FILE* fp;
    freopen_s(&fp, "CONIN$", "rb", stdin);
    freopen_s(&fp, "CONOUT$", "wb", stdout);
    freopen_s(&fp, "CONOUT$", "wb", stderr);

    // Make sure C++ iostreams are synced with stdio
    std::ios::sync_with_stdio(true);

    // Clear error flags that may be set during rebinding
    std::wcout.clear();
    std::cout.clear();
    std::wcerr.clear();
    std::cerr.clear();

    // (Optional) Disable buffering if you want immediate output
    // setvbuf(stdout, nullptr, _IONBF, 0);
    // setvbuf(stderr, nullptr, _IONBF, 0);
}

static void HandleSpeedHotkey(UINT id)
{
    switch (id) {
    case HOTKEY_ID_INCREASE:
    case HOTKEY_ID_INCREASE_SHIFT:
    case HOTKEY_ID_INCREASE_NUMPAD:
        ApplySpeedDelta(kSpeedStep);
        break;
    case HOTKEY_ID_DECREASE:
    case HOTKEY_ID_DECREASE_NUMPAD:
        ApplySpeedDelta(-kSpeedStep);
        break;
    default:
        break;
    }
}

static DWORD WINAPI Worker(LPVOID)
{
    g_workerThreadId.store(GetCurrentThreadId(), std::memory_order_relaxed);

    // Ensure this thread has a message queue before other threads try PostThreadMessage().
    MSG initMsg{};
    PeekMessage(&initMsg, nullptr, WM_NULL, WM_NULL, PM_NOREMOVE);

    CreateAndBindConsole();
    log_startup_info();
    log_message("Worker start\n");
#if TARGET == TARGET_STARCRAFT
    std::vector<std::string> possibleTitles = {
        "Brood War",
        "StarCraft II",
    };
    bool titleFound = false;
    const std::string currentTitle = get_main_window_title_utf8();
    for (const auto& title : possibleTitles) {
        if (currentTitle == title) {
            titleFound = true;
            break;
        }
    }
    if (!titleFound) {
        std::string message = "Unexpected main window title. Expected one of: ";
        for (const auto& title : possibleTitles) {
            message += "\"" + title + "\" ";
        }
        message += "but found: \"" + currentTitle + "\"\n";
        log_message(message);
    }
#endif
    if (!hookInstall()) {
        log_message("Hook installation reported errors\n");
    }

    bool decRegistered = RegisterHotKey(nullptr, HOTKEY_ID_DECREASE, HOTKEY_MODIFIERS, HOTKEY_VK_DECREASE);
    bool incRegistered = RegisterHotKey(nullptr, HOTKEY_ID_INCREASE, HOTKEY_MODIFIERS, HOTKEY_VK_INCREASE);
    bool incShiftRegistered = RegisterHotKey(nullptr, HOTKEY_ID_INCREASE_SHIFT, HOTKEY_MODIFIERS_SHIFT, HOTKEY_VK_INCREASE);
    bool incNumpadRegistered = RegisterHotKey(nullptr, HOTKEY_ID_INCREASE_NUMPAD, HOTKEY_MODIFIERS, HOTKEY_VK_INCREASE_NUMPAD);
    bool decNumpadRegistered = RegisterHotKey(nullptr, HOTKEY_ID_DECREASE_NUMPAD, HOTKEY_MODIFIERS, HOTKEY_VK_DECREASE_NUMPAD);
    if (!decRegistered) {
        log_message("Failed to register hotkey Ctrl+- for speed decrease\n");
    }
    if (!incRegistered) {
        log_message("Failed to register hotkey Ctrl+= for speed increase\n");
    }
    if (!incShiftRegistered) {
        log_message("Failed to register hotkey Ctrl+Shift+= for speed increase\n");
    }
    if (!incNumpadRegistered) {
        log_message("Failed to register hotkey Ctrl+Numpad+ for speed increase\n");
    }
    if (!decNumpadRegistered) {
        log_message("Failed to register hotkey Ctrl+Numpad- for speed decrease\n");
    }
    if (decRegistered || incRegistered || incShiftRegistered || incNumpadRegistered || decNumpadRegistered) {
        log_message("Hotkeys active: Ctrl+= / Ctrl+Shift+= / Ctrl+Numpad+ (faster), Ctrl+- / Ctrl+Numpad- (slower)\n");
        ShowSpeedFeedback(g_fakeTime.GetSpeedFactor());
    }

    MSG msg;
    while (true) {
        BOOL gm = GetMessage(&msg, nullptr, 0, 0);
        if (gm == 0) break;          // WM_QUIT
        if (gm == -1) {
            log_message("GetMessage failed in worker thread\n");
            break;
        }
        if (msg.message == WM_HOTKEY) {
            HandleSpeedHotkey(static_cast<UINT>(msg.wParam));
        }
    }

    if (decRegistered) UnregisterHotKey(nullptr, HOTKEY_ID_DECREASE);
    if (incRegistered) UnregisterHotKey(nullptr, HOTKEY_ID_INCREASE);
    if (incShiftRegistered) UnregisterHotKey(nullptr, HOTKEY_ID_INCREASE_SHIFT);
    if (incNumpadRegistered) UnregisterHotKey(nullptr, HOTKEY_ID_INCREASE_NUMPAD);
    if (decNumpadRegistered) UnregisterHotKey(nullptr, HOTKEY_ID_DECREASE_NUMPAD);

    g_workerThreadId.store(0, std::memory_order_relaxed);
    return 0;
}

static void hookUninstall()
{
    const DWORD workerThreadId = g_workerThreadId.load(std::memory_order_relaxed);
    if (workerThreadId != 0) {
        if (!PostThreadMessage(workerThreadId, WM_QUIT, 0, 0)) {
            log_message("Failed to post quit message to worker thread\n");
        }
    }
}

// ---------- DllMain ----------
BOOL APIENTRY DllMain(HMODULE hModule, DWORD ul_reason_for_call, LPVOID)
{
    switch (ul_reason_for_call)
    {
    case DLL_PROCESS_ATTACH:
    {
        DisableThreadLibraryCalls(hModule);
        // Do work off the loader lock
        DWORD threadId = 0;
        HANDLE thread = CreateThread(nullptr, 0, Worker, nullptr, 0, &threadId);
        if (thread) {
            g_workerThreadId.store(threadId, std::memory_order_relaxed);
            CloseHandle(thread);
        }
        else {
            g_workerThreadId.store(0, std::memory_order_relaxed);
        }
        break;
    }
    case DLL_PROCESS_DETACH:
        hookUninstall();
        break;
    case DLL_THREAD_ATTACH:
    case DLL_THREAD_DETACH:
    default:
        break;
    }
    return TRUE;
}
