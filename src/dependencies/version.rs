pub(super) fn compare_versions(left: &str, right: &str) -> std::cmp::Ordering {
    if let (Some(left), Some(right)) = (Semver::parse(left), Semver::parse(right)) {
        return left.cmp(&right);
    }
    let components = |value: &str| {
        value
            .split('.')
            .map(|part| part.parse::<u64>().unwrap_or(u64::MAX))
            .collect::<Vec<_>>()
    };
    components(left).cmp(&components(right))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Semver {
    pub(super) major: u64,
    pub(super) minor: u64,
    pub(super) patch: u64,
    prerelease: Vec<Prerelease>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Prerelease {
    Number(u64),
    Text(String),
}

impl Ord for Prerelease {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (Self::Number(left), Self::Number(right)) => left.cmp(right),
            (Self::Number(_), Self::Text(_)) => std::cmp::Ordering::Less,
            (Self::Text(_), Self::Number(_)) => std::cmp::Ordering::Greater,
            (Self::Text(left), Self::Text(right)) => left.cmp(right),
        }
    }
}

impl PartialOrd for Prerelease {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Semver {
    pub(super) fn parse(value: &str) -> Option<Self> {
        let value = value.strip_prefix('v').unwrap_or(value);
        let value = value.split_once('+').map_or(value, |(base, _)| base);
        let (numbers, prerelease) = value
            .split_once('-')
            .map_or((value, None), |(numbers, suffix)| (numbers, Some(suffix)));
        let mut numbers = numbers.split('.');
        let major = numbers.next()?.parse().ok()?;
        let minor = numbers.next()?.parse().ok()?;
        let patch = numbers.next()?.parse().ok()?;
        if numbers.next().is_some() {
            return None;
        }
        let prerelease = prerelease
            .map(|value| {
                value
                    .split('.')
                    .map(|part| {
                        part.parse()
                            .map(Prerelease::Number)
                            .unwrap_or_else(|_| Prerelease::Text(part.to_string()))
                    })
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        Some(Self {
            major,
            minor,
            patch,
            prerelease,
        })
    }
}

impl Ord for Semver {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.major, self.minor, self.patch)
            .cmp(&(other.major, other.minor, other.patch))
            .then_with(
                || match (self.prerelease.is_empty(), other.prerelease.is_empty()) {
                    (true, false) => std::cmp::Ordering::Greater,
                    (false, true) => std::cmp::Ordering::Less,
                    _ => self.prerelease.cmp(&other.prerelease),
                },
            )
    }
}

impl PartialOrd for Semver {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg(feature = "native")]
pub(super) fn commit_version(value: &str) -> bool {
    (7..=40).contains(&value.len()) && value.bytes().all(|byte| byte.is_ascii_hexdigit())
}

pub(super) fn locked_satisfies(locked: &str, requested: &str) -> bool {
    match (Semver::parse(locked), Semver::parse(requested)) {
        (Some(locked), Some(requested)) => locked >= requested,
        _ => locked == requested,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cmp::Ordering::{Equal, Greater, Less};

    #[test]
    fn minimum_versions_use_semver_precedence() {
        for (left, right, expected) in [
            ("1.0.0-beta.1", "1.0.0", Less),
            ("1.0.0", "1.0.0-beta.1", Greater),
            ("1.0.0-beta.2", "1.0.0-beta.11", Less),
            ("1.0.0-1", "1.0.0-alpha", Less),
            ("v1.0.0+build.1", "1.0.0+build.2", Equal),
            ("1.10.0", "1.9.0", Greater),
        ] {
            assert_eq!(compare_versions(left, right), expected, "{left} vs {right}");
        }
    }
}
