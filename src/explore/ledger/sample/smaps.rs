use super::PAGE;
use std::sync::OnceLock;

const ARENA_ALIGN: usize = 64 << 20;

#[derive(Default)]
pub(in crate::explore::ledger) struct Vma {
    pub(in crate::explore::ledger) start: usize,
    pub(in crate::explore::ledger) end: usize,
    pub(in crate::explore::ledger) perms: String,
    pub(in crate::explore::ledger) path: String,
    pub(in crate::explore::ledger) rss: u64,
}

pub(in crate::explore::ledger) fn dedupe_vmas(vmas: Vec<Vma>) -> (Vec<Vma>, usize) {
    let total = vmas.len();
    let mut out: Vec<Vma> = Vec::with_capacity(total);
    for vma in vmas {
        if out.last().is_none_or(|last| vma.start > last.start) {
            out.push(vma);
        }
    }
    let dropped = total - out.len();
    (out, dropped)
}

pub(super) fn read_smaps() -> (Vec<Vma>, u32, usize) {
    let mut retries = 0;
    loop {
        let text = std::fs::read_to_string("/proc/self/smaps").unwrap_or_default();
        let vmas = parse_smaps(&text);
        let ascending = vmas.windows(2).all(|w| w[1].start > w[0].start);
        if ascending || retries >= 3 {
            let (vmas, dropped) = dedupe_vmas(vmas);
            return (vmas, retries, dropped);
        }
        retries += 1;
    }
}

pub(in crate::explore::ledger) fn sample_valid(
    rows_sum: u64,
    statm_before: u64,
    statm_after: u64,
) -> bool {
    let kernel = statm_before.max(statm_after);
    rows_sum
        <= kernel
            .saturating_add(kernel / 100 * 15)
            .saturating_add(16 << 20)
}

fn parse_smaps(text: &str) -> Vec<Vma> {
    let mut out: Vec<Vma> = Vec::new();
    for line in text.lines() {
        let first = line.split_whitespace().next().unwrap_or("");
        let is_header = first.contains('-')
            && first
                .split('-')
                .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_hexdigit()));
        if is_header {
            let mut parts = line.splitn(6, ' ');
            let range = parts.next().unwrap_or("");
            let perms = parts.next().unwrap_or("").to_string();
            let _offset = parts.next();
            let _dev = parts.next();
            let _inode = parts.next();
            let path = parts.next().unwrap_or("").trim().to_string();
            let (a, b) = range.split_once('-').unwrap_or(("0", "0"));
            out.push(Vma {
                start: usize::from_str_radix(a, 16).unwrap_or(0),
                end: usize::from_str_radix(b, 16).unwrap_or(0),
                perms,
                path,
                rss: 0,
            });
        } else if let Some(rest) = line.strip_prefix("Rss:") {
            let kb: u64 = rest
                .trim()
                .trim_end_matches("kB")
                .trim()
                .parse()
                .unwrap_or(0);
            if let Some(last) = out.last_mut() {
                last.rss = kb * 1024;
            }
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    ProgramFile,
    DataFile,
    Stack,
    Arena,
    Brk,
    ProgramBss,
    OtherAnon,
    Special,
}

fn is_program_path(path: &str, exe: &str) -> bool {
    let bare = path.trim_end_matches(" (deleted)");
    bare == exe
        || bare.starts_with("/usr/")
        || bare.starts_with("/lib")
        || bare.starts_with("/opt/")
}

pub(super) fn classify(vmas: &[Vma], exe: &str) -> Vec<Kind> {
    let mut kinds = Vec::with_capacity(vmas.len());
    for (i, vma) in vmas.iter().enumerate() {
        let previous = i.checked_sub(1).map(|j| &vmas[j]);
        let adjacent = previous.filter(|p| p.end == vma.start);
        let kind = if vma.path == "[heap]" {
            Kind::Brk
        } else if vma.path == "[stack]" {
            Kind::Stack
        } else if vma.path.starts_with('[') {
            Kind::Special
        } else if !vma.path.is_empty() {
            if is_program_path(&vma.path, exe) {
                Kind::ProgramFile
            } else {
                Kind::DataFile
            }
        } else if vma.perms.starts_with("rw")
            && adjacent.is_some_and(|p| {
                p.perms.starts_with("---") && p.path.is_empty() && p.end - p.start <= (1 << 20)
            })
            && vma.start % ARENA_ALIGN != 0
        {
            Kind::Stack
        } else if vma.perms.starts_with("rw")
            && vma.start % ARENA_ALIGN == 0
            && vma.end - vma.start <= ARENA_ALIGN
        {
            Kind::Arena
        } else if adjacent.is_some_and(|p| {
            !p.path.is_empty() && !p.path.starts_with('[') && is_program_path(&p.path, exe)
        }) && vma.perms.starts_with("rw")
        {
            Kind::ProgramBss
        } else {
            Kind::OtherAnon
        };
        kinds.push(kind);
    }
    kinds
}

pub(super) fn resident_of(start: usize, len: usize) -> Option<u64> {
    if len == 0 {
        return Some(0);
    }
    let first = start & !(PAGE - 1);
    let last = (start + len + PAGE - 1) & !(PAGE - 1);
    let pages = (last - first) / PAGE;
    let mut vec = vec![0u8; pages];
    // SAFETY: the address is page aligned, the vector holds one byte per page. A range that is
    // no longer mapped makes the call fail with ENOMEM.
    let result =
        unsafe { libc::mincore(first as *mut libc::c_void, last - first, vec.as_mut_ptr()) };
    if result != 0 {
        return None;
    }
    let mut bytes = 0u64;
    for (i, page) in vec.iter().enumerate() {
        if page & 1 == 1 {
            let page_start = first + i * PAGE;
            let lo = page_start.max(start);
            let hi = (page_start + PAGE).min(start + len);
            bytes += hi.saturating_sub(lo) as u64;
        }
    }
    Some(bytes)
}

pub(super) fn safe_read(address: usize) -> Option<usize> {
    use std::os::unix::fs::FileExt;
    static MEM: OnceLock<Option<std::fs::File>> = OnceLock::new();
    let file = MEM
        .get_or_init(|| std::fs::File::open("/proc/self/mem").ok())
        .as_ref()?;
    let mut word = [0u8; 8];
    file.read_exact_at(&mut word, address as u64).ok()?;
    Some(usize::from_ne_bytes(word))
}

pub(super) fn arena_tops(vmas: &[Vma], kinds: &[Kind]) -> Vec<(usize, usize)> {
    let heaps: Vec<(usize, usize)> = vmas
        .iter()
        .zip(kinds)
        .filter(|(_, k)| **k == Kind::Arena)
        .map(|(v, _)| (v.start, v.end))
        .collect();
    let read = |at: usize| -> usize { safe_read(at).unwrap_or(0) };
    let inside = |p: usize| heaps.iter().find(|(s, e)| p >= *s + 32 && p + 16 <= *e);
    let mut tops = Vec::new();
    for (start, _) in &heaps {
        let state = read(*start);
        if !(*start + 32..=*start + 64).contains(&state) {
            continue;
        }
        for offset in (0..512).step_by(8) {
            let value = read(state + offset);
            if value % 16 != 0 {
                continue;
            }
            let Some((heap_start, heap_end)) = inside(value) else {
                continue;
            };
            let size = read(value + 8) & !7;
            let heap_size = read(*heap_start + 16);
            if size >= 32 && value + size == *heap_start + heap_size && value + size <= *heap_end {
                tops.push((value, size));
                break;
            }
        }
    }
    tops
}
