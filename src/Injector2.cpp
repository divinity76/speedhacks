#include <windows.h>
#include <stdexcept>
#include <string>
#include <iostream>
#include <filesystem>
#include <cstdlib>
#include <cerrno>
#include <limits>
#undef max // wtf msvc defines max, breaking std::numeric_limits<...>::max()
static void xThrowLastError(size_t line, const std::string& step) {
	DWORD errorCode = GetLastError();
	throw std::runtime_error("line " + std::to_string(line) + ": step " + step + ": errorCode: " + std::to_string(errorCode));
}
#define throwLastError(step) xThrowLastError(__LINE__, step)
static bool IsProcessElevated()
{
	HANDLE hToken = nullptr;
	if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &hToken))
		return false;

	TOKEN_ELEVATION elev{};
	DWORD size = 0;
	BOOL ok = GetTokenInformation(hToken, TokenElevation, &elev, sizeof(elev), &size);
	CloseHandle(hToken);

	return ok && elev.TokenIsElevated;
}
#define LOG(msg) std::cout << msg << std::endl;
static bool TryParsePidFromString(const std::string& text, DWORD& pidOut) {
	if (text.empty()) return false;
	char* endPtr = nullptr;
	errno = 0;
	unsigned long value = std::strtoul(text.c_str(), &endPtr, 10);
	if (errno != 0 || endPtr == nullptr || *endPtr != '\0') return false;
	if (value == 0 || value > std::numeric_limits<DWORD>::max()) return false;
	pidOut = static_cast<DWORD>(value);
	return true;
}
static bool TryResolvePidFromWindowTitle(const std::string& title, DWORD& pidOut, std::string& error) {
	HWND hwnd = FindWindowA(nullptr, title.c_str());
	if (!hwnd) {
		DWORD le = GetLastError();
		error = "Could not find a window with title: " + title;
		if (le != 0) {
			error += " (GetLastError=" + std::to_string(le) + ")";
		}
		return false;
	}
	LOG("FindWindowA(nullptr, title) returned HWND: " << hwnd);
	DWORD windowPid = 0;
	if (GetWindowThreadProcessId(hwnd, &windowPid) == 0 || windowPid == 0) {
		DWORD le = GetLastError();
		error = "Failed to resolve PID for window title: " + title;
		if (le != 0) {
			error += " (GetLastError=" + std::to_string(le) + ")";
		}
		return false;
	}
	pidOut = windowPid;
	return true;
}
static int realMain(int argc, char* argv[]) {
	if(!IsProcessElevated()) {
		std::cerr << "This program must be run as administrator.\n";
		return 1;
	}
	if (argc != 3) {
		std::cerr << "Usage: injector.exe <dll> <pid-or-window-title>\n";
		return 1;
	}
	std::string dll = std::string(argv[1]);
	if (!std::filesystem::exists(dll)) {
		std::cerr << "DLL file does not exist: " << dll << "\n";
		return 1;
	}
	if (1) {
		std::string realpath = std::filesystem::absolute(dll).string();
		if (realpath != dll) {
			std::cout << "Using absolute path: " << realpath << "\n";
			dll = realpath;
		}
	}

	const std::string targetArg = argv[2];
	DWORD pid = 0;
	std::string windowError;
	if (TryParsePidFromString(targetArg, pid)) {
		LOG("Using numeric PID argument: " << pid);
	}
	else if (TryResolvePidFromWindowTitle(targetArg, pid, windowError)) {
		LOG("Resolved window title '" << targetArg << "' to PID: " << pid);
	}
	else {
		std::cerr << windowError << "\n";
		return 1;
	}

	// Step 1: Open target process
	LOG("OpenProcess PID " << pid);
	HANDLE hProcess = OpenProcess(PROCESS_CREATE_THREAD | PROCESS_QUERY_INFORMATION |
		PROCESS_VM_OPERATION | PROCESS_VM_WRITE | PROCESS_VM_READ,
		FALSE, pid);
	if (!hProcess) throwLastError("OpenProcess");

	// Step 2: Allocate memory in target process
	LOG("VirtualAllocEx size " << (dll.size() + 1));
	LPVOID pRemotePath = VirtualAllocEx(hProcess, nullptr, dll.size() + 1,
		MEM_COMMIT | MEM_RESERVE, PAGE_READWRITE);
	if (!pRemotePath) {
		CloseHandle(hProcess);
		throwLastError("VirtualAllocEx");
	}

	// Step 3: Write DLL path to allocated memory
	SIZE_T written;
	LOG("WriteProcessMemory: " << pRemotePath << " " << dll.c_str());
	if (!WriteProcessMemory(hProcess, pRemotePath, dll.c_str(), dll.size() + 1, &written)) {
		VirtualFreeEx(hProcess, pRemotePath, 0, MEM_RELEASE);
		CloseHandle(hProcess);
		throwLastError("WriteProcessMemory");
	}

	// Step 4: Get address of LoadLibraryA
	HMODULE hKernel32 = GetModuleHandleA("kernel32.dll");
	LOG("GetModuleHandleA(kernel32): " << hKernel32);
	if (!hKernel32) {
		VirtualFreeEx(hProcess, pRemotePath, 0, MEM_RELEASE);
		CloseHandle(hProcess);
		throwLastError("GetModuleHandleA(kernel32)");
	}

	LPVOID pLoadLibrary = (LPVOID)GetProcAddress(hKernel32, "LoadLibraryA");
	LOG("GetProcAddress(LoadLibraryA): " << pLoadLibrary);
	if (!pLoadLibrary) {
		VirtualFreeEx(hProcess, pRemotePath, 0, MEM_RELEASE);
		CloseHandle(hProcess);
		throwLastError("GetProcAddress(LoadLibraryA)");
	}

	// Step 5: Create remote thread to load the DLL
	HANDLE hThread = CreateRemoteThread(hProcess, nullptr, 0,
		(LPTHREAD_START_ROUTINE)pLoadLibrary,
		pRemotePath, 0, nullptr);
	LOG("CreateRemoteThread: " << hThread);
	if (!hThread) {
		VirtualFreeEx(hProcess, pRemotePath, 0, MEM_RELEASE);
		CloseHandle(hProcess);
		throwLastError("CreateRemoteThread");
	}

	// Wait for thread to complete
	LOG("WaitForSingleObject INFINITE");
	WaitForSingleObject(hThread, INFINITE);
#ifdef _WIN32
	{
		DWORD exitCode = 0;
		if (!GetExitCodeThread(hThread, &exitCode)) {
			DWORD le = GetLastError();
			LOG("GetExitCodeThread failed, GetLastError=" << le);
		}
		else if (exitCode == STILL_ACTIVE) {
			LOG("Thread still active (unexpected after an INFINITE wait).");
		}
		else {
#if defined(_WIN64)
			// On x64, DWORD cannot hold a 64-bit HMODULE.
			LOG("Remote thread exit code: " << exitCode
				<< " (note: cannot reliably hold 64-bit HMODULE on x64).");
#else
			// On x86, exitCode contains the HMODULE returned by LoadLibraryA.
			LOG("Remote thread exit code (HMODULE): " << exitCode);
			HMODULE remoteModule = reinterpret_cast<HMODULE>(static_cast<uintptr_t>(exitCode));
			if (remoteModule) {
				LOG("LoadLibrary succeeded. Remote HMODULE=" << remoteModule);
			}
			else {
				LOG("LoadLibrary failed in target process (HMODULE == NULL).");
			}
#endif
		}
	}
#else
	(void)hThread; // suppress unused variable warning on non-Windows
	LOG("GetExitCodeThread not available on this platform.");
#endif



	// Cleanup
	LOG("VirtualFreeEx")
	VirtualFreeEx(hProcess, pRemotePath, 0, MEM_RELEASE);
	CloseHandle(hThread);
	CloseHandle(hProcess);

	std::cout << "DLL injected successfully.\n";
	return 0;
}
static void print_exception(const std::exception& e, int level = 0) {
	std::cerr << std::string(level * 2, ' ')
		<< typeid(e).name() << ": " << e.what() << '\n';
	try {
		std::rethrow_if_nested(e);
	}
	catch (const std::exception& nested) {
		print_exception(nested, level + 1);
	}
	catch (...) {
		std::cerr << std::string((level + 1) * 2, ' ')
			<< "non-std nested exception\n";
	}
}
int main(int argc, char** argv) {
#define hardcoded_args 1
#if defined(hardcoded_args) && hardcoded_args > 0
	static const char* hardcoded_argv[] = {
		&argv[0][0],
		"SpeedDLL64.dll",
		"Assassin's Creed Valhalla",//"StarCraft II",//"Brood War", //
		""
	};
	argc = 3;
	argv = const_cast<char**>(hardcoded_argv);
#endif
	int ret = -1;
	try {
		ret = realMain(argc, argv);
	}
	catch (const std::exception& ex) {
		std::cerr << "Unhandled exception:\n";
		print_exception(ex);
	}
	catch (...) {
		std::cerr << "Unhandled non-standard exception\n";
	}
	std::cout << "Injector exiting with code " << ret << "\n";
	std::cout << "Press Enter to close...\n";
	std::cin.get();
	return ret;
}
