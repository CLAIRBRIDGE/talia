use super::*;
use std::ffi::OsString;

fn try_path_with_room(path: &Path, additional: usize) -> Result<OsString, String> {
    let source = path.as_os_str();
    let capacity = source
        .len()
        .checked_add(additional)
        .ok_or("seen file path length overflow")?;
    let mut copy = OsString::new();
    copy.try_reserve_exact(capacity)
        .map_err(|error| format!("seen file path allocation failed: {error}"))?;
    copy.push(source);
    Ok(copy)
}

pub(in super::super) fn try_clone_path(path: &Path) -> Result<PathBuf, String> {
    try_path_with_room(path, 0).map(PathBuf::from)
}

impl Files {
    pub(super) fn try_file_name(
        &mut self,
        folder: &Path,
        kind: &str,
        partition: usize,
    ) -> Result<PathBuf, String> {
        use std::io::Write as _;

        let next_file = self
            .next_file
            .checked_add(1)
            .ok_or("the seen file sequence is exhausted")?;
        let mut bytes = [0; "move-255-18446744073709551615".len()];
        let mut remaining = &mut bytes[..];
        write!(&mut remaining, "{kind}-{partition:03}-{next_file:08}")
            .map_err(|_| "seen file name exceeds its fixed buffer")?;
        let unused = remaining.len();
        let name =
            std::str::from_utf8(&bytes[..bytes.len() - unused]).expect("a formatted file name");
        let separator = folder
            .as_os_str()
            .as_encoded_bytes()
            .last()
            .is_some_and(|&byte| !std::path::is_separator(char::from(byte)));
        let mut path = try_path_with_room(folder, name.len() + usize::from(separator))?;
        if separator {
            path.push(std::path::MAIN_SEPARATOR_STR);
        }
        path.push(name);
        self.next_file = next_file;
        Ok(PathBuf::from(path))
    }
}
