use super::*;

const TLC_HEAP_EXHAUSTED: &str = "@!@!@STARTMSG 2185:0 @!@!@\nStarting... (2026-11-16 13:51:14)\n@!@!@ENDMSG 2185 @!@!@\n@!@!@STARTMSG 2189:0 @!@!@\nComputing initial states...\n@!@!@ENDMSG 2189 @!@!@\n@!@!@STARTMSG 1002:1 @!@!@\nOut Of Memory. There are probably too many initial states.\n@!@!@ENDMSG 1002 @!@!@\n";

#[test]
fn tlc_heap_exhaustion_is_a_memory_end_and_a_plain_timeout_keeps_its_text() {
    let memory = "TLC exceeded its memory limit of 256 MB";
    let timeout = "Java/TLC timed out and was terminated";
    assert_eq!(tlc_output::timeout_text(TLC_HEAP_EXHAUSTED, 256), memory);
    assert_eq!(
        tlc_output::timeout_text("java.lang.OutOfMemoryError: Java heap space\n", 256),
        memory
    );
    assert_eq!(tlc_output::timeout_text("", 256), timeout);
    assert_eq!(
        tlc_output::timeout_text(
            "@!@!@STARTMSG 2189:0 @!@!@\nComputing initial states...\n@!@!@ENDMSG 2189 @!@!@\n",
            256
        ),
        timeout
    );
    assert_eq!(
        tlc_output::timeout_text(
            "/\\ value = \"java.lang.OutOfMemoryError: Java heap space\"",
            256
        ),
        timeout
    );
}
