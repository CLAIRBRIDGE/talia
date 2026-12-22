use super::PAGE;
use serde_json::{Value, json};

fn attr(segment: &str, head: &str, name: &str) -> u64 {
    let Some(at) = segment.find(head) else {
        return 0;
    };
    let rest = &segment[at..];
    let end = rest.find("/>").unwrap_or(rest.len());
    let rest = &rest[..end];
    let key = format!("{name}=\"");
    rest.find(&key)
        .and_then(|k| {
            let value = &rest[k + key.len()..];
            value[..value.find('"')?].parse().ok()
        })
        .unwrap_or(0)
}

pub(super) fn malloc_info_xml() -> String {
    let mut buffer: *mut libc::c_char = std::ptr::null_mut();
    let mut length: libc::size_t = 0;
    // SAFETY: open_memstream gives a stream that writes into `buffer`; the stream is closed
    // before the buffer is read, and the buffer is freed with free.
    unsafe {
        let stream = libc::open_memstream(&mut buffer, &mut length);
        if stream.is_null() {
            return String::new();
        }
        libc::malloc_info(0, stream);
        let closed = libc::fclose(stream) == 0;
        let text = if closed && !buffer.is_null() {
            String::from_utf8_lossy(std::slice::from_raw_parts(buffer.cast::<u8>(), length))
                .into_owned()
        } else {
            String::new()
        };
        libc::free(buffer.cast());
        text
    }
}

fn free_classes3(segment: &str) -> [u64; 3] {
    let mut classes = [0u64; 3];
    for line in segment.lines() {
        let line = line.trim_start();
        if !(line.starts_with("<size ") || line.starts_with("<unsorted ")) {
            continue;
        }
        let from = attr(line, "<", "from");
        let total = attr(line, "<", "total");
        let class = if from < PAGE as u64 {
            0
        } else if from < 64 << 10 {
            1
        } else {
            2
        };
        classes[class] += total;
    }
    classes
}

#[cfg(test)]
pub(in crate::explore::ledger) fn free_classes3_for_test(segment: &str) -> [u64; 3] {
    free_classes3(segment)
}

fn free_classes(segment: &str) -> (u64, u64, u64, u64) {
    let (mut small_bytes, mut small_chunks, mut big_bytes, mut big_chunks) = (0, 0, 0, 0);
    for line in segment.lines() {
        let line = line.trim_start();
        if !(line.starts_with("<size ") || line.starts_with("<unsorted ")) {
            continue;
        }
        let from = attr(line, "<", "from");
        let total = attr(line, "<", "total");
        let count = attr(line, "<", "count");
        if from < PAGE as u64 {
            small_bytes += total;
            small_chunks += count;
        } else {
            big_bytes += total;
            big_chunks += count;
        }
    }
    (small_bytes, small_chunks, big_bytes, big_chunks)
}

pub(super) fn arenas(xml: &str) -> (Vec<Value>, Value) {
    let mut out = Vec::new();
    let mut at = 0;
    let mut tail_from = 0;
    let (mut sum_small, mut sum_big, mut sum_top, mut sum_fast) = (0u64, 0u64, 0u64, 0u64);
    while let Some(found) = xml[at..].find("<heap nr=\"") {
        let begin = at + found;
        let Some(close) = xml[begin..].find("</heap>") else {
            break;
        };
        let segment = &xml[begin..begin + close];
        let nr = attr(segment, "<heap nr=\"", "nr");
        let fast_count = attr(segment, "<total type=\"fast\"", "count");
        let fast = attr(segment, "<total type=\"fast\"", "size");
        let rest_count = attr(segment, "<total type=\"rest\"", "count");
        let rest = attr(segment, "<total type=\"rest\"", "size");
        let current = attr(segment, "<system type=\"current\"", "size");
        let (small_bytes, small_chunks, big_bytes, big_chunks) = free_classes(segment);
        let by_size = free_classes3(segment);
        let top = rest.saturating_sub(small_bytes.saturating_sub(fast) + big_bytes);
        sum_small += small_bytes;
        sum_big += big_bytes;
        sum_top += top;
        sum_fast += fast;
        out.push(json!({
            "nr": nr,
            "system": current,
            "fast_free": fast,
            "fast_chunks": fast_count,
            "rest_free_incl_top": rest,
            "rest_chunks": rest_count,
            "class_under_page": by_size[0],
            "class_page_to_64k": by_size[1],
            "class_64k_and_up": by_size[2],
            "free_under_page": small_bytes,
            "free_under_page_chunks": small_chunks,
            "free_page_or_more": big_bytes,
            "free_page_or_more_chunks": big_chunks,
            "top_est": top,
            "in_use_est": current.saturating_sub(fast + rest),
        }));
        at = begin + close + "</heap>".len();
        tail_from = at;
    }
    let tail = &xml[tail_from..];
    let global = json!({
        "fast_free": attr(tail, "<total type=\"fast\"", "size"),
        "rest_free_incl_top": attr(tail, "<total type=\"rest\"", "size"),
        "mmap_chunks": attr(tail, "<total type=\"mmap\"", "count"),
        "mmap_bytes": attr(tail, "<total type=\"mmap\"", "size"),
        "system_current": attr(tail, "<system type=\"current\"", "size"),
        "system_max": attr(tail, "<system type=\"max\"", "size"),
        "free_under_page": sum_small,
        "free_page_or_more": sum_big,
        "top_est": sum_top,
        "fast_free_sum": sum_fast,
    });
    (out, global)
}

pub(super) fn mib(bytes: i64) -> f64 {
    (bytes as f64 / 1048576.0 * 1000.0).round() / 1000.0
}
