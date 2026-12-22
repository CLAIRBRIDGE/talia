use std::cell::{Cell, RefCell};

thread_local! {
    static ACTIVE: Cell<bool> = const { Cell::new(false) };
    static STOPPED: RefCell<Option<String>> = const { RefCell::new(None) };
    static COUNT: Cell<u32> = const { Cell::new(0) };
}

const CHECK_EVERY: u32 = 4096;

#[cfg(feature = "native")]
pub(crate) struct Active(bool);

#[cfg(feature = "native")]
pub(crate) fn active() -> Active {
    Active(ACTIVE.replace(true))
}

#[cfg(feature = "native")]
impl Drop for Active {
    fn drop(&mut self) {
        ACTIVE.set(self.0);
        take();
    }
}

pub(crate) fn stopped() -> bool {
    if !ACTIVE.get() {
        return false;
    }
    if STOPPED.with_borrow(Option::is_some) {
        return true;
    }
    let count = COUNT.get().wrapping_add(1);
    COUNT.set(count);
    (alarm() || count.is_multiple_of(CHECK_EVERY)) && check_now().is_err()
}

pub(crate) fn check_now() -> Result<(), String> {
    if !ACTIVE.get() {
        return Ok(());
    }
    if let Some(reason) = STOPPED.with_borrow(Clone::clone) {
        return Err(reason);
    }
    check().inspect_err(|reason| STOPPED.set(Some(reason.clone())))
}

pub(crate) fn take() -> Option<String> {
    COUNT.set(0);
    STOPPED.take()
}

#[cfg(feature = "native")]
fn alarm() -> bool {
    crate::symbolic::stop::text_alarm()
}

#[cfg(not(feature = "native"))]
fn alarm() -> bool {
    false
}

#[cfg(feature = "native")]
fn check() -> Result<(), String> {
    crate::symbolic::stop::text_check()
}

#[cfg(not(feature = "native"))]
fn check() -> Result<(), String> {
    Ok(())
}

pub(crate) fn stop_point(checked: &crate::check::Checked) -> crate::ast::Result<()> {
    check_now().map_err(|reason| {
        take();
        checked.declarations[0].span.error(reason)
    })
}
