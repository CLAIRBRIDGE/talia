use serde::{Deserialize, Serialize};

pub const NO_TEXT_FLAG: &str = "no-source-text";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceFile {
    pub file: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub text: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
}

impl SourceFile {
    fn records(&self, text: &str) -> bool {
        match (&self.text, &self.sha256) {
            (Some(recorded), _) => recorded == text,
            (None, Some(hash)) => *hash == crate::hash::checksum(text.as_bytes()),
            (None, None) => false,
        }
    }
}

pub fn record<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
    text: bool,
) -> Vec<SourceFile> {
    files
        .into_iter()
        .map(|(file, source)| SourceFile {
            file: file.to_string(),
            text: text.then(|| source.to_string()),
            sha256: (!text).then(|| crate::hash::checksum(source.as_bytes())),
        })
        .collect()
}

pub fn with_sources(json: String, sources: &[SourceFile]) -> String {
    with_field(json, "sources", sources)
}

pub fn with_field(json: String, name: &str, value: &(impl Serialize + ?Sized)) -> String {
    let value = serde_json::to_string(value).expect("a report field is JSON");
    match json.rfind('}') {
        Some(end) => format!(
            "{},{}:{value}{}",
            json[..end].trim_end(),
            serde_json::Value::from(name),
            &json[end..]
        ),
        None => json,
    }
}

pub fn difference(recorded: &[SourceFile], current: &[(&str, &str)]) -> Option<String> {
    for (at, entry) in recorded.iter().enumerate() {
        let Some((name, text)) = current.get(at) else {
            return Some(format!(
                "the check read {}, which the model does not load now",
                entry.file
            ));
        };
        if entry.text.is_none() && entry.sha256.is_none() {
            return Some(format!(
                "the record of {} has neither its text nor its hash",
                entry.file
            ));
        }
        if !entry.records(text) {
            return Some(if *name == entry.file {
                format!("{name} is not the text that the check read")
            } else {
                format!(
                    "{name} is not the text that the check read (the check named it {})",
                    entry.file
                )
            });
        }
    }
    current
        .get(recorded.len())
        .map(|(name, _)| format!("the model loads {name}, which the check did not read"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODEL: [(&str, &str); 2] = [("main.tal", "use lib\n"), ("lib.tal", "pub const a = 1\n")];

    #[test]
    fn the_same_files_are_the_same_model_with_text_or_hash() {
        for text in [true, false] {
            let recorded = record(MODEL, text);
            assert_eq!(recorded[0].text.is_some(), text);
            assert_eq!(recorded[0].sha256.is_some(), !text);
            assert_eq!(difference(&recorded, &MODEL), None);
            let elsewhere = [("m/main.tal", MODEL[0].1), ("m/lib.tal", MODEL[1].1)];
            assert_eq!(difference(&recorded, &elsewhere), None);
        }
    }

    #[test]
    fn the_first_file_that_differs_is_named() {
        for text in [true, false] {
            let recorded = record(MODEL, text);
            let edited = [MODEL[0], ("lib.tal", "pub const a = 2\n")];
            assert_eq!(
                difference(&recorded, &edited).unwrap(),
                "lib.tal is not the text that the check read"
            );
            assert_eq!(
                difference(&recorded, &MODEL[..1]).unwrap(),
                "the check read lib.tal, which the model does not load now"
            );
            let more = [MODEL[0], MODEL[1], ("new.tal", "")];
            assert_eq!(
                difference(&recorded, &more).unwrap(),
                "the model loads new.tal, which the check did not read"
            );
        }
        let empty = [SourceFile {
            file: "main.tal".into(),
            text: None,
            sha256: None,
        }];
        assert!(difference(&empty, &MODEL[..1]).unwrap().contains("neither"));
    }

    #[test]
    fn the_record_is_the_last_field_of_the_report() {
        let sources = record(MODEL[..1].iter().copied(), false);
        let json = with_sources(r#"{"format":"talia-check-v1","jobs":[]}"#.into(), &sources);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        assert_eq!(
            value["sources"][0]["sha256"],
            crate::hash::checksum(MODEL[0].1.as_bytes())
        );
        assert!(json.ends_with("}]}"), "{json}");
    }
}
