#[cfg(not(target_arch = "wasm32"))]
pub use std::time::Instant;

#[cfg(target_arch = "wasm32")]
mod browser {
    use std::{ops::Add, time::Duration};
    #[link(wasm_import_module = "env")]
    unsafe extern "C" {
        fn talia_now_ms() -> f64;
    }
    #[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
    pub struct Instant(f64);
    impl Instant {
        pub fn now() -> Self {
            Self(unsafe { talia_now_ms() })
        }
        pub fn elapsed(self) -> Duration {
            Self::now().duration_since(self)
        }
        pub fn duration_since(self, earlier: Self) -> Duration {
            Duration::from_secs_f64(((self.0 - earlier.0) / 1000.0).max(0.0))
        }
        pub fn saturating_duration_since(self, earlier: Self) -> Duration {
            self.duration_since(earlier)
        }
    }
    impl Add<Duration> for Instant {
        type Output = Self;
        fn add(self, rhs: Duration) -> Self {
            Self(self.0 + rhs.as_secs_f64() * 1000.0)
        }
    }
}
#[cfg(target_arch = "wasm32")]
pub use browser::Instant;
