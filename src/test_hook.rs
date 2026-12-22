#[cfg(any(test, feature = "test-hooks"))]
#[macro_export]
macro_rules! test_hook {
    ($name:literal) => {
        ::std::env::var(concat!("TALIA_TEST_", $name))
    };
    (os $name:literal) => {
        ::std::env::var_os(concat!("TALIA_TEST_", $name))
    };
    (name $name:literal) => {
        concat!("TALIA_TEST_", $name)
    };
}

#[cfg(not(any(test, feature = "test-hooks")))]
#[macro_export]
macro_rules! test_hook {
    ($name:literal) => {
        ::std::result::Result::<String, ::std::env::VarError>::Err(::std::env::VarError::NotPresent)
    };
    (os $name:literal) => {
        ::std::option::Option::<::std::ffi::OsString>::None
    };
    (name $name:literal) => {
        ""
    };
}

pub const ENABLED: bool = cfg!(any(test, feature = "test-hooks"));

pub fn var(name: &str) -> Result<String, std::env::VarError> {
    if ENABLED && !name.is_empty() {
        std::env::var(name)
    } else {
        Err(std::env::VarError::NotPresent)
    }
}

pub fn var_os(name: &str) -> Option<std::ffi::OsString> {
    if ENABLED && !name.is_empty() {
        std::env::var_os(name)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_unit_tests_read_the_hooks_and_the_names_keep_their_prefix() {
        const { assert!(super::ENABLED) };
        assert_eq!(
            crate::test_hook!(name "HOOK_MODULE_SELF_CHECK"),
            "TALIA_TEST_HOOK_MODULE_SELF_CHECK"
        );
        assert_eq!(
            crate::test_hook!("HOOK_MODULE_SELF_CHECK_UNSET"),
            Err(std::env::VarError::NotPresent)
        );
        assert_eq!(crate::test_hook!(os "HOOK_MODULE_SELF_CHECK_UNSET"), None);
        assert_eq!(super::var(""), Err(std::env::VarError::NotPresent));
    }
}
