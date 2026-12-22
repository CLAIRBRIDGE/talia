pub(crate) struct Offsets {
    bytes: Vec<usize>,
    length: usize,
}

impl Offsets {
    pub(crate) fn new(source: &str) -> Self {
        let mut bytes = Vec::with_capacity(source.len() + 1);
        for (byte, character) in source.char_indices() {
            bytes.push(byte);
            if character.len_utf16() == 2 {
                bytes.push(source.len());
            }
        }
        bytes.push(source.len());
        Self {
            bytes,
            length: source.len(),
        }
    }
    pub(crate) fn byte(&self, offset: usize) -> usize {
        self.bytes.get(offset).copied().unwrap_or(self.length)
    }
}

#[cfg(any(feature = "native", test))]
pub(crate) fn apply<S: AsRef<str>>(source: &str, edits: &[(usize, usize, S)]) -> String {
    if edits.windows(2).any(|pair| pair[1].1 > pair[0].0) {
        let mut output = source.to_owned();
        for (start, end, text) in edits {
            output.replace_range(*start..*end, text.as_ref());
        }
        return output;
    }
    let mut output = String::with_capacity(source.len());
    let mut cursor = 0;
    for (start, end, text) in edits.iter().rev() {
        output.push_str(&source[cursor..*start]);
        output.push_str(text.as_ref());
        cursor = *end;
    }
    output.push_str(&source[cursor..]);
    output
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_source_edits_preserve_unicode_and_coincident_insertions() {
        let source = "😀x\n".repeat(20_000);
        let index = Offsets::new(&source);
        let mut edits = Vec::new();
        for i in (0..20_000).rev() {
            let at = index.byte(i * 4 + 2);
            edits.push((at, at, "a"));
            edits.push((at, at, "b"));
        }
        assert_eq!(apply(&source, &edits), "😀bax\n".repeat(20_000));
        assert_eq!(index.byte(1), source.len());
        let edits = [(1, 2, "long"), (0, 2, "z")];
        let mut expected = "abc".to_owned();
        for (start, end, text) in edits {
            expected.replace_range(start..end, text);
        }
        assert_eq!(apply("abc", &edits), expected);
    }
}
