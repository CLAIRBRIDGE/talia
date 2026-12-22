pub(super) fn incremental_encoding_disabled_for_fixture() -> bool {
    match std::env::var("TALIA_TEST_STORAGE_ENCODING_ARM").as_deref() {
        Ok("off") => true,
        Err(std::env::VarError::NotPresent) => false,
        arm => panic!("invalid storage encoding arm: {arm:?}"),
    }
}

pub(super) fn level_compression_disabled_for_fixture() -> bool {
    match std::env::var("TALIA_TEST_LEVEL_COMPRESSION_ARM").as_deref() {
        Ok("off") => true,
        Ok("on") | Err(std::env::VarError::NotPresent) => false,
        arm => panic!("unexpected level compression arm: {arm:?}"),
    }
}
