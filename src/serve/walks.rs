use super::stepping::step_error;
use super::*;

const KEPT_WALKS: usize = 16;

#[derive(Default)]
pub(super) struct Walks {
    shared: Walk,
    keyed: Mutex<Vec<(String, Walk)>>,
}

impl Walks {
    pub(super) fn for_request(&self, body: &str, start: bool) -> Result<Walk, (u16, String)> {
        let key = serde_json::from_str::<serde_json::Value>(body)
            .ok()
            .and_then(|value| value.get("walk").cloned())
            .filter(|key| !key.is_null());
        let Some(key) = key else {
            return Ok(Arc::clone(&self.shared));
        };
        let Some(key) = key.as_str().filter(|key| valid_key(key)) else {
            return Err(step_error(
                "request",
                "walk must be 1 to 64 letters, digits, _ or -",
                None,
                400,
            ));
        };
        let mut keyed = self
            .keyed
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let walk = match keyed.iter().position(|(name, _)| name == key) {
            Some(index) => keyed.remove(index).1,
            None if start => Walk::default(),
            None => return Ok(Walk::default()),
        };
        keyed.push((key.to_string(), Arc::clone(&walk)));
        if keyed.len() > KEPT_WALKS {
            keyed.remove(0);
        }
        Ok(walk)
    }
}

fn valid_key(key: &str) -> bool {
    (1..=64).contains(&key.len())
        && key
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failed_assert_is_not_offered_as_a_step() {
        let folder = std::env::temp_dir().join(format!("talia-walk-assert-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("asserted.tal");
        std::fs::write(
            &path,
            "state n: 0..3\n\ninit { n = 0 }\n\naction go {\n  assert small { n < 1 }\n  next { n' = if n < 3 { n + 1 } else { 0 } }\n}\n\nstep { go }\n\nspec main {}\n",
        )
        .unwrap();
        let cache = RevisionCache::new(vec![path]);
        let walks = Walks::default();
        let body = r#"{"scenario":"main"}"#;
        assert_eq!(
            step_start_json(&cache, body, &walks.for_request(body, true).unwrap()).0,
            200
        );
        let successors = |state: &str| {
            let body = format!(r#"{{"state":"{state}"}}"#);
            let (status, response) =
                step_successors_json(&cache, &body, &walks.for_request(&body, false).unwrap());
            assert_eq!(status, 200, "{response}");
            let response: serde_json::Value = serde_json::from_str(&response).unwrap();
            response["transitions"].as_array().unwrap().clone()
        };
        let first = successors("0");
        assert_eq!(first.len(), 1, "{first:?}");
        let next = first[0]["successor"].as_str().unwrap().to_string();
        let second = successors(&next);
        let _ = std::fs::remove_dir_all(&folder);
        assert_eq!(second.len(), 1, "{second:?}");
        assert_eq!(second[0]["changes"][0]["before"], 1, "{second:?}");
        assert_eq!(second[0]["changes"][0]["after"], 2, "{second:?}");
    }

    #[test]
    fn each_key_walks_on_its_own_and_the_least_recent_is_dropped() {
        let cache = RevisionCache::new(vec![PathBuf::from(
            "examples/public/drafts/handshake-execution.tal",
        )]);
        let walks = Walks::default();
        let start = |walk: &str| {
            let body = format!(r#"{{"scenario":"main"{walk}}}"#);
            step_start_json(&cache, &body, &walks.for_request(&body, true).unwrap()).0
        };
        let successors = |walk: &str| {
            let body = format!(r#"{{"state":"0"{walk}}}"#);
            step_successors_json(&cache, &body, &walks.for_request(&body, false).unwrap())
        };
        let states = |walk: &str| {
            let walk = walks
                .for_request(&format!("{{\"x\":0{walk}}}"), false)
                .unwrap();
            let guard = walk.lock().unwrap();
            guard.as_ref().map(|session| session.states.len())
        };
        let a = r#","walk":"tab-a""#;
        let b = r#","walk":"tab_B9""#;
        assert_eq!(start(a), 200);
        assert_eq!(successors(a).0, 200);
        let walked = states(a).unwrap();
        assert!(walked > 1);
        let (status, response) = successors(b);
        assert_eq!(status, 409, "{response}");
        assert!(response.contains("start a stepping session first"));
        assert_eq!(start(b), 200);
        assert_eq!(states(b), Some(1));
        assert_eq!(states(a), Some(walked));
        assert_eq!(states(""), None);
        assert_eq!(start(""), 200);
        assert_eq!(states(r#","walk":null"#), Some(1));
        assert_eq!(states(a), Some(walked));
        let longest = format!(r#"{{"walk":"{}"}}"#, "x".repeat(64));
        assert!(walks.for_request(&longest, false).is_ok());
        let too_long = format!(r#""{}""#, "x".repeat(65));
        for bad in [
            r#""""#,
            "7",
            r#""a b""#,
            r#""ä""#,
            r#""a/b""#,
            too_long.as_str(),
        ] {
            let body = format!(r#"{{"walk":{bad}}}"#);
            assert_eq!(
                walks.for_request(&body, true).err().unwrap().0,
                400,
                "{bad}"
            );
        }
        for index in 0..14 {
            assert_eq!(start(format!(r#","walk":"k{index}""#).as_str()), 200);
        }
        assert_eq!(states(b), Some(1));
        let held = walks
            .for_request(&format!("{{{}}}", &a[1..]), false)
            .unwrap();
        for index in 0..14 {
            assert_eq!(states(format!(r#","walk":"k{index}""#).as_str()), Some(1));
        }
        assert_eq!(states(b), Some(1));
        assert_eq!(start(r#","walk":"k14""#), 200);
        assert_eq!(Arc::strong_count(&held), 1);
        assert_eq!(held.lock().unwrap().as_ref().unwrap().states.len(), walked);
        let (status, response) = successors(a);
        assert_eq!(status, 409, "{response}");
        assert!(response.contains("start a stepping session first"));
        assert_eq!(states(b), Some(1));
        assert_eq!(states(r#","walk":"k0""#), Some(1));
    }
}
