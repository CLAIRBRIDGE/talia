use clap::ColorChoice;
use std::io::IsTerminal;

pub(super) fn report_color(choice: ColorChoice) -> bool {
    let no_color = std::env::var_os("NO_COLOR");
    let dumb = std::env::var_os("TERM").is_some_and(|term| term == "dumb");
    let wanted = wants_color(
        choice,
        std::io::stdout().is_terminal() && !dumb,
        no_color.as_deref().is_some_and(|value| !value.is_empty()),
    );
    wanted && (console_accepts_ansi() || matches!(choice, ColorChoice::Always))
}

fn wants_color(choice: ColorChoice, terminal: bool, no_color: bool) -> bool {
    match choice {
        ColorChoice::Always => true,
        ColorChoice::Never => false,
        ColorChoice::Auto => terminal && !no_color,
    }
}

fn console_accepts_ansi() -> bool {
    anstyle_query::windows::enable_ansi_colors().unwrap_or(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_value_and_no_color() {
        for terminal in [false, true] {
            for no_color in [false, true] {
                assert!(wants_color(ColorChoice::Always, terminal, no_color));
                assert!(!wants_color(ColorChoice::Never, terminal, no_color));
                assert_eq!(
                    wants_color(ColorChoice::Auto, terminal, no_color),
                    terminal && !no_color
                );
            }
        }
    }
}
