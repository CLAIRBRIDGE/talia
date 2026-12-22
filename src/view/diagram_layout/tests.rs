use super::{layout, record};

fn points(out: &str) -> Vec<Vec<(i64, i64)>> {
    out.lines()
        .filter(|line| line.starts_with("route "))
        .map(|line| {
            let p: Vec<i64> = line
                .split(' ')
                .skip(11)
                .filter_map(|s| s.parse().ok())
                .collect();
            p.chunks(2).map(|c| (c[0], c[1])).collect()
        })
        .collect()
}

fn route_line(out: &str, k: usize) -> Vec<&str> {
    out.lines()
        .find(|line| line.starts_with(&format!("route {k} ")))
        .map(|line| line.split(' ').collect())
        .unwrap_or_default()
}

#[test]
fn the_output_starts_with_its_version_and_an_empty_diagram_has_a_size_only() {
    assert_eq!(layout("v 2\n"), "v 2\nsize 0 0 0 0 0\n");
    assert!(layout("v 2\ndir R\nnode 600 360 1 0\n").starts_with("v 2\nsize "));
}

#[test]
fn a_return_leaves_at_the_bottom_runs_under_the_drawing_and_comes_into_the_left_side() {
    let out = layout(
        "v 2\ndir R\nnode 600 360 1 0\nnode 600 360 0 0\nedge 0 1 300 170\nedge 1 0 300 170\n",
    );
    let back = route_line(&out, 1);
    assert_eq!(
        &back[2..4],
        ["b", "1"],
        "out at the bottom of state 1: {out}"
    );
    assert_eq!(&back[5..7], ["l", "0"], "in at the left of state 0: {out}");
    assert_eq!(back[8], "1", "marked as a return: {out}");
    let pts = points(&out);
    let lowest = |k: usize| pts[k].iter().map(|p| p.1).max().unwrap_or(0);
    assert!(
        lowest(1) > lowest(0),
        "its lane is under the forward arrow: {out}"
    );
}

#[test]
fn every_part_of_a_route_is_level_or_upright() {
    let out = layout(
        "v 2\ndir D\nmax 2700\nnode 600 360 1 0\nnode 900 360 0 0\nnode 600 360 0 0\n\
         edge 0 1 400 170\nedge 0 2 400 170\nedge 1 2 400 170\nedge 2 0 400 170\nedge 2 2 400 170\n",
    );
    for pts in points(&out) {
        for w in pts.windows(2) {
            assert!(w[0].0 == w[1].0 || w[0].1 == w[1].1, "{out}");
        }
    }
}

#[test]
fn the_route_line_sets_the_spacing_and_refuses_a_number_outside_its_range() {
    let body = "dir R\nnode 600 360 1 0\nnode 600 360 0 0\nnode 600 360 0 0\nedge 0 1 300 170\nedge 0 2 300 170\n";
    let near = layout(&format!(
        "v 2\nroute 200 160 140 170 120 90 140 70 15\n{body}"
    ));
    let far = layout(&format!(
        "v 2\nroute 2000 160 140 170 120 90 140 70 15\n{body}"
    ));
    let height = |out: &str| {
        out.lines()
            .nth(1)
            .and_then(|l| l.split(' ').nth(2)?.parse::<i64>().ok())
            .unwrap_or(0)
    };
    assert!(
        height(&far) > height(&near),
        "more row spacing, a taller drawing: {near} {far}"
    );
    let refused = layout(&format!(
        "v 2\nroute 1 160 140 170 120 90 140 70 15\n{body}"
    ));
    assert!(
        refused.starts_with("v 2\nerror 2 the rows number is 1; it must be from 80 to 3200"),
        "{refused}"
    );
    let ends: serde_json::Value = serde_json::from_str(&record(&format!(
        "v 2\nroute 80 360 100 120 60 40 300 0 8\n{body}"
    )))
    .unwrap();
    assert_eq!(ends["knobs"]["rows"], 80);
    assert_eq!(ends["knobs"]["port"], 360);
    assert_eq!(ends["knobs"]["corner"], 0);
}
