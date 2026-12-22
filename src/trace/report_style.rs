#[derive(Clone, Copy)]
pub(super) struct Paint {
    on: bool,
}

impl Paint {
    pub(super) fn new(on: bool) -> Self {
        Self { on }
    }

    fn wrap(self, code: &str, text: &str) -> String {
        if !self.on {
            return text.to_string();
        }
        text.split('\n')
            .map(|line| {
                if line.is_empty() {
                    String::new()
                } else {
                    format!("\x1b[{code}m{line}\x1b[0m")
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    }

    pub(super) fn fail(self, text: &str) -> String {
        self.wrap("1;31", text)
    }

    pub(super) fn pass(self, text: &str) -> String {
        self.wrap("32", text)
    }

    pub(super) fn info(self, text: &str) -> String {
        self.wrap("33", text)
    }

    pub(super) fn red(self, text: &str) -> String {
        self.wrap("31", text)
    }

    pub(super) fn bold(self, text: &str) -> String {
        self.wrap("1", text)
    }

    pub(super) fn dim(self, text: &str) -> String {
        self.wrap("2", text)
    }
}

pub(super) fn visible_width(line: &str) -> usize {
    let mut width = 0;
    let mut rest = line;
    while let Some(start) = rest.find("\x1b[") {
        width += rest[..start].chars().count();
        let code = &rest[start + 2..];
        match code.find(|character: char| !character.is_ascii_digit() && character != ';') {
            Some(end) if code[end..].starts_with('m') => rest = &code[end + 1..],
            _ => {
                width += 2;
                rest = code;
            }
        }
    }
    width + rest.chars().count()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn off_returns_the_text_unchanged() {
        let paint = Paint::new(false);
        for text in ["✗ deadlock:", "two\nlines", ""] {
            assert_eq!(paint.fail(text), text);
            assert_eq!(paint.pass(text), text);
            assert_eq!(paint.info(text), text);
            assert_eq!(paint.red(text), text);
            assert_eq!(paint.bold(text), text);
            assert_eq!(paint.dim(text), text);
        }
    }

    #[test]
    fn on_closes_the_code_on_each_line() {
        let paint = Paint::new(true);
        assert_eq!(paint.fail("✗"), "\x1b[1;31m✗\x1b[0m");
        assert_eq!(paint.pass("✓"), "\x1b[32m✓\x1b[0m");
        assert_eq!(paint.info("•"), "\x1b[33m•\x1b[0m");
        assert_eq!(paint.red("Holds"), "\x1b[31mHolds\x1b[0m");
        assert_eq!(paint.bold("safe"), "\x1b[1msafe\x1b[0m");
        assert_eq!(paint.dim("a\n\nb"), "\x1b[2ma\x1b[0m\n\n\x1b[2mb\x1b[0m");
    }

    #[test]
    fn width_counts_visible_characters() {
        let paint = Paint::new(true);
        let line = format!("{} {} holds", paint.pass("✓"), paint.bold("safe"));
        assert_eq!(line.chars().count(), "✓ safe holds".chars().count() + 17);
        assert_eq!(visible_width(&line), "✓ safe holds".chars().count());
        assert_eq!(visible_width("✗ safe"), "✗ safe".chars().count());
        assert_eq!(visible_width("a\x1b[b"), "a\x1b[b".chars().count());
    }
}
