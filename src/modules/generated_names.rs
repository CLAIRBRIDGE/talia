use std::borrow::Cow;

const LOCAL: &str = "$local_";
const INDEX: &str = "$index_";

fn generated(kind: &str, name: &str, count: usize) -> String {
    match count {
        1 => format!("{kind}{name}"),
        _ => format!("{kind}{count}${name}"),
    }
}

pub(super) fn local(name: &str, count: usize) -> String {
    generated(LOCAL, name, count)
}

pub(super) fn index(name: &str, count: usize) -> String {
    generated(INDEX, name, count)
}

fn is_word(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

pub(super) fn prefix(text: &str) -> Option<usize> {
    let rest = text
        .strip_prefix(LOCAL)
        .or_else(|| text.strip_prefix(INDEX))?;
    let counted = rest.trim_start_matches(|character: char| character.is_ascii_digit());
    let name = match counted.strip_prefix('$') {
        Some(name) if counted.len() < rest.len() => name,
        _ => rest,
    };
    name.starts_with(is_word).then(|| text.len() - name.len())
}

pub(crate) fn authored_name(name: &str) -> &str {
    prefix(name).map_or(name, |length| &name[length..])
}

pub(super) fn authored_local(name: &str) -> Option<&str> {
    let authored = authored_name(name);
    (name.starts_with(LOCAL) && authored != name).then_some(authored)
}

pub(crate) fn authored_text(text: &str) -> Cow<'_, str> {
    if !text.contains(LOCAL) && !text.contains(INDEX) {
        return text.into();
    }
    let mut output = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find('$') {
        output.push_str(&rest[..at]);
        rest = &rest[at..];
        match prefix(rest) {
            Some(length) => rest = &rest[length..],
            None => {
                output.push('$');
                rest = &rest[1..];
            }
        }
    }
    output.push_str(rest);
    output.into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_generated_name_reads_back_as_the_authored_name() {
        for name in ["n", "n_2", "_x", "local_n"] {
            for count in 1..4 {
                assert_eq!(authored_name(&local(name, count)), name);
                assert_eq!(authored_name(&index(name, count)), name);
            }
        }
        assert_eq!(local("n", 1), "$local_n");
        assert_eq!(local("n", 2), "$local_2$n");
        assert_eq!(index("i", 1), "$index_i");
        assert_eq!(authored_local("$local_2$n"), Some("n"));
        for name in ["n", "$index_i", "$local_"] {
            assert_eq!(authored_local(name), None);
        }
        for name in [
            "n",
            "local_n",
            "$enabled$go",
            "$local",
            "$local_",
            "$localn",
            "$local_2$",
        ] {
            assert_eq!(authored_name(name), name);
        }
    }

    #[test]
    fn a_text_shows_each_binder_as_the_user_wrote_it() {
        for (text, authored) in [
            ("($local_p, k)", "(p, k)"),
            ("Used(k: $local_p)", "Used(k: p)"),
            (
                "cs.q'[$index_p] = $local_p + $local_2$p",
                "cs.q'[p] = p + p",
            ),
            (
                "duplicate local binding $local_n",
                "duplicate local binding n",
            ),
            ("G_$enabled$go and a $ sign", "G_$enabled$go and a $ sign"),
            ("$local_p or $enabled$go, $", "p or $enabled$go, $"),
            ("no generated name", "no generated name"),
        ] {
            assert_eq!(authored_text(text), authored);
        }
    }
}
