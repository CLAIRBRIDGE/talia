pub(super) fn tenths(v: f64) -> i64 {
    (v * 10.0).round() as i64
}

fn project_w(desired: &[i64], gap: i64, weight: &[i64]) -> Vec<i64> {
    let off: Vec<i64> = (0..desired.len() as i64).map(|i| i * gap).collect();
    let mut blocks: Vec<(i64, i64, usize)> = Vec::new();
    for ((&d, &o), &w) in desired.iter().zip(&off).zip(weight) {
        blocks.push((w * (d - o), w, 1));
        while blocks.len() > 1 {
            let (s2, w2, n2) = blocks[blocks.len() - 1];
            let (s1, w1, n1) = blocks[blocks.len() - 2];
            if (s1 as i128) * (w2 as i128) > (s2 as i128) * (w1 as i128) {
                blocks.pop();
                let last = blocks.len() - 1;
                blocks[last] = (s1 + s2, w1 + w2, n1 + n2);
            } else {
                break;
            }
        }
    }
    let mut out = Vec::with_capacity(desired.len());
    for (s, w, n) in blocks {
        let mean = (2 * s + w).div_euclid(2 * w);
        out.extend(std::iter::repeat_n(mean, n));
    }
    out.iter().zip(&off).map(|(y, o)| y + o).collect()
}

pub(super) fn spread(desired: &[i64], lo: i64, hi: i64, gap: i64, weight: &[i64]) -> Vec<i64> {
    let m = desired.len() as i64;
    if m == 0 {
        return Vec::new();
    }
    if (m - 1) * gap > hi - lo {
        return if m > 1 {
            (0..m)
                .map(|i| lo + (i * (hi - lo)).div_euclid(m - 1))
                .collect()
        } else {
            vec![(lo + hi).div_euclid(2)]
        };
    }
    let clamped: Vec<i64> = desired.iter().map(|&d| d.clamp(lo, hi.max(lo))).collect();
    let mut pos = project_w(&clamped, gap, weight);
    if let (Some(&first), Some(&last)) = (pos.first(), pos.last()) {
        if last - first > hi - lo {
            return (0..m)
                .map(|i| lo + (i * (hi - lo)).div_euclid(m - 1))
                .collect();
        }
        if first < lo {
            pos.iter_mut().for_each(|p| *p += lo - first);
        } else if last > hi {
            pos.iter_mut().for_each(|p| *p -= last - hi);
        }
    }
    pos
}

pub(super) type Room = (usize, usize, i64, i64);

pub(super) fn greedy(seq: &[(i64, i64)], cs: &[Option<i64>]) -> (Vec<i64>, usize, Vec<Room>) {
    let mut runs: Vec<Room> = Vec::new();
    let mut first = 0;
    let (mut lo, mut hi) = seq[0];
    for (i, &(a0, b0)) in seq.iter().enumerate().skip(1) {
        let (a, b) = (lo.max(a0), hi.min(b0));
        if a <= b {
            (lo, hi) = (a, b);
        } else {
            runs.push((first, i - 1, lo, hi));
            first = i;
            (lo, hi) = (a0, b0);
        }
    }
    runs.push((first, seq.len() - 1, lo, hi));
    let mut levels = vec![0i64; seq.len()];
    let mut room = vec![(0, 0, 0, 0); seq.len()];
    let last = seq.len() - 1;
    for &(f, l, a, b) in &runs {
        let mut inner: Vec<i64> = (f..=l).filter_map(|i| cs[i]).collect();
        inner.sort_unstable();
        let mut want = if inner.is_empty() {
            (a + b).div_euclid(2)
        } else {
            inner[(inner.len() - 1) / 2]
        };
        if f == 0 && seq[0].0 == seq[0].1 {
            want = seq[0].0;
        } else if l == last && seq[last].0 == seq[last].1 {
            want = seq[last].0;
        }
        let v = want.max(a).min(b);
        for i in f..=l {
            levels[i] = v;
            room[i] = (f, l, a, b);
        }
    }
    (levels, runs.len() - 1, room)
}

pub(super) fn least(start: (i64, i64), seq: &[(i64, i64)], end: (i64, i64)) -> usize {
    let (mut cur, mut n) = (start, 0);
    for &(lo, hi) in seq.iter().chain(std::iter::once(&end)) {
        let (x, y) = (cur.0.max(lo), cur.1.min(hi));
        if x <= y {
            cur = (x, y);
        } else {
            n += 1;
            cur = (lo, hi);
        }
    }
    n
}
