#[cfg(target_os = "linux")]
use std::fs;
use std::path::Path;

#[cfg(target_os = "linux")]
pub(super) fn physical_memory_bytes() -> Result<u64, String> {
    let text = fs::read_to_string("/proc/meminfo")
        .map_err(|error| format!("cannot read physical memory from /proc/meminfo: {error}"))?;
    let line = text
        .lines()
        .find(|line| line.starts_with("MemTotal:"))
        .ok_or("/proc/meminfo has no MemTotal entry")?;
    let kib = line
        .split_whitespace()
        .nth(1)
        .ok_or("/proc/meminfo MemTotal has no value")?
        .parse::<u64>()
        .map_err(|error| format!("invalid /proc/meminfo MemTotal: {error}"))?;
    let physical = kib.saturating_mul(1024);
    Ok(super::cgroup::limit_bytes().map_or(physical, |limit| limit.min(physical)))
}

#[cfg(target_os = "macos")]
pub(super) fn physical_memory_bytes() -> Result<u64, String> {
    use std::ffi::CString;
    let name = CString::new("hw.memsize").unwrap();
    let mut value = 0u64;
    let mut length = std::mem::size_of::<u64>();
    // SAFETY: both output pointers refer to initialized storage of the advertised size.
    let result = unsafe {
        libc::sysctlbyname(
            name.as_ptr(),
            (&mut value as *mut u64).cast(),
            &mut length,
            std::ptr::null_mut(),
            0,
        )
    };
    if result == -1 {
        Err(format!(
            "cannot read physical memory with sysctl hw.memsize: {}",
            std::io::Error::last_os_error()
        ))
    } else {
        Ok(value)
    }
}

#[cfg(windows)]
pub(super) fn physical_memory_bytes() -> Result<u64, String> {
    #[repr(C)]
    struct MemoryStatus {
        length: u32,
        memory_load: u32,
        total_physical: u64,
        available_physical: u64,
        total_page_file: u64,
        available_page_file: u64,
        total_virtual: u64,
        available_virtual: u64,
        available_extended_virtual: u64,
    }
    #[link(name = "Kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(status: *mut MemoryStatus) -> i32;
    }
    let mut status = MemoryStatus {
        length: std::mem::size_of::<MemoryStatus>() as u32,
        memory_load: 0,
        total_physical: 0,
        available_physical: 0,
        total_page_file: 0,
        available_page_file: 0,
        total_virtual: 0,
        available_virtual: 0,
        available_extended_virtual: 0,
    };
    // SAFETY: Windows writes exactly the structure whose size is in `length`.
    if unsafe { GlobalMemoryStatusEx(&mut status) } == 0 {
        Err(format!(
            "cannot read physical memory with GlobalMemoryStatusEx: {}",
            std::io::Error::last_os_error()
        ))
    } else {
        Ok(status.total_physical)
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
pub(super) fn physical_memory_bytes() -> Result<u64, String> {
    Err("automatic memory budgeting is unsupported on this platform; pass --memory-limit MB".into())
}

#[cfg(unix)]
pub(super) fn free_disk_bytes(path: &Path) -> Result<u64, String> {
    use std::{ffi::CString, os::unix::ffi::OsStrExt};
    let path = CString::new(path.as_os_str().as_bytes())
        .map_err(|_| format!("cache path contains a NUL byte: {}", path.display()))?;
    let mut status = std::mem::MaybeUninit::<libc::statvfs>::uninit();
    // SAFETY: `path` is NUL-terminated and statvfs initializes the output on success.
    if unsafe { libc::statvfs(path.as_ptr(), status.as_mut_ptr()) } == -1 {
        return Err(format!(
            "cannot inspect free disk space for native spill: {}",
            std::io::Error::last_os_error()
        ));
    }
    // SAFETY: statvfs returned success.
    let status = unsafe { status.assume_init() };
    #[allow(clippy::useless_conversion)]
    let blocks = u64::from(status.f_bavail);
    #[allow(clippy::useless_conversion)]
    let fragment = u64::from(status.f_frsize);
    Ok(blocks.saturating_mul(fragment))
}

#[cfg(windows)]
pub(super) fn free_disk_bytes(path: &Path) -> Result<u64, String> {
    use std::os::windows::ffi::OsStrExt;
    #[link(name = "Kernel32")]
    unsafe extern "system" {
        fn GetDiskFreeSpaceExW(
            directory: *const u16,
            available: *mut u64,
            total: *mut u64,
            free: *mut u64,
        ) -> i32;
    }
    let directory = path
        .as_os_str()
        .encode_wide()
        .chain(std::iter::once(0))
        .collect::<Vec<_>>();
    let mut available = 0;
    // SAFETY: the path is NUL-terminated and the output pointer is valid.
    if unsafe {
        GetDiskFreeSpaceExW(
            directory.as_ptr(),
            &mut available,
            std::ptr::null_mut(),
            std::ptr::null_mut(),
        )
    } == 0
    {
        Err(format!(
            "cannot inspect free disk space for native spill: {}",
            std::io::Error::last_os_error()
        ))
    } else {
        Ok(available)
    }
}

#[cfg(not(any(unix, windows)))]
pub(super) fn free_disk_bytes(_path: &Path) -> Result<u64, String> {
    Err("native spill is unavailable on this platform".into())
}
