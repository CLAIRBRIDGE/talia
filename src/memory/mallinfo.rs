use std::sync::OnceLock;

type Mallinfo2 = unsafe extern "C" fn() -> libc::mallinfo2;

#[cfg(test)]
thread_local! {
    static MISSING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub fn force_missing(missing: bool) {
    MISSING.with(|cell| cell.set(missing));
}

fn lookup() -> Option<Mallinfo2> {
    static LOOKUP: OnceLock<Option<Mallinfo2>> = OnceLock::new();
    #[cfg(test)]
    if MISSING.with(std::cell::Cell::get) {
        return None;
    }
    *LOOKUP.get_or_init(|| {
        let symbol = unsafe { libc::dlsym(libc::RTLD_DEFAULT, c"mallinfo2".as_ptr()) };
        (!symbol.is_null())
            .then(|| unsafe { std::mem::transmute::<*mut libc::c_void, Mallinfo2>(symbol) })
    })
}

pub fn read() -> Option<libc::mallinfo2> {
    lookup().map(|function| unsafe { function() })
}

pub fn available() -> bool {
    lookup().is_some()
}

pub fn state() -> &'static str {
    if available() {
        "available"
    } else {
        "not available"
    }
}
