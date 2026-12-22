use super::*;

pub(super) fn find_fp_page(
    run: &RunMeta,
    file: &File,
    cached: &mut Option<(usize, Vec<RunEntry>)>,
    target: &RunEntry,
    pages: &mut u64,
) -> Result<bool, String> {
    use std::cmp::Ordering::{Equal, Greater, Less};

    let mut range = run.pages_of(target.fp);
    let side = |entries: &[RunEntry]| {
        if target < &entries[0] {
            Less
        } else if target > entries.last().unwrap() {
            Greater
        } else {
            Equal
        }
    };
    if let Some((page, entries)) = cached {
        match side(entries) {
            Less => range.end = range.end.min(*page),
            Greater => range.start = range.start.max(*page + 1),
            Equal => return Ok(entries.binary_search(target).is_ok()),
        }
    }
    while range.start < range.end {
        let page = range.start + (range.end - range.start) / 2;
        let entries = run.read_page(file, page)?;
        *pages += 1;
        let direction = side(&entries);
        let found = direction == Equal && entries.binary_search(target).is_ok();
        *cached = Some((page, entries));
        match direction {
            Less => range.end = page,
            Greater => range.start = page + 1,
            Equal => return Ok(found),
        }
    }
    Ok(false)
}
