#[cfg(target_os = "linux")]
pub fn read_resident_bytes() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/self/statm").ok()?;
    let pages = text.split_whitespace().nth(1)?.parse::<u64>().ok()?;
    // SAFETY: sysconf reads a constant of the system.
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    Some(pages.saturating_mul(u64::try_from(page).ok()?))
}

#[cfg(target_os = "macos")]
pub fn read_resident_bytes() -> Option<u64> {
    let mut info = std::mem::MaybeUninit::<libc::mach_task_basic_info>::uninit();
    let mut count = libc::MACH_TASK_BASIC_INFO_COUNT;
    // SAFETY: task_info writes this structure when called with this flavor
    // and count. Only read it after the kernel reports success.
    unsafe {
        let status = libc::task_info(
            libc::mach_task_self(),
            libc::MACH_TASK_BASIC_INFO,
            info.as_mut_ptr().cast(),
            &mut count,
        );
        (status == libc::KERN_SUCCESS && count == libc::MACH_TASK_BASIC_INFO_COUNT)
            .then(|| info.assume_init().resident_size)
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub fn read_resident_bytes() -> Option<u64> {
    None
}
