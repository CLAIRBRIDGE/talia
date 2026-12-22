use super::*;

#[test]
fn the_label_round_trips_through_the_payload_prefix() {
    for label in [0, 1, 255, 256, u32::MAX] {
        let mut payload = edge_payload(label).to_vec();
        payload.extend_from_slice(&[9, 9, 9]);
        assert_eq!(payload_label(&payload), Ok(label));
    }
}

#[test]
fn a_payload_without_a_label_is_an_error() {
    for payload in [&[][..], &[1, 2, 3][..]] {
        assert!(payload_label(payload).unwrap_err().contains("no label"));
    }
}

#[test]
fn edges_keep_the_first_label_across_source_reentry_and_reordering() {
    let choices = [[0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 1, 0], [2, 1, 0]];
    for mut code in 0..choices.len().pow(6) {
        let mut capture = Capture::empty(Vec::new(), None);
        let mut seen = HashSet::default();
        let mut expected = Vec::new();
        let mut labels = Vec::new();
        for label in 0..6 {
            let edge = choices[code % choices.len()];
            code /= choices.len();
            if seen.insert(edge) {
                expected.push(edge);
                labels.push(label);
            }
            capture.record_edge(edge, label);
        }
        assert_eq!(capture.edges, expected);
        assert_eq!(capture.edge_labels, labels);
        assert_eq!(capture.bytes, 6 * expected.len());
    }
}

#[test]
fn grouped_edges_release_a_wide_source_and_keep_the_graph_limit() {
    let mut capture = Capture::empty(Vec::new(), Some(4098 * 6));
    for id in 0..4096 {
        capture.record_edge([0, id, 0], id);
    }
    capture.record_edge([1, 2, 0], 1);
    capture.record_edge([2, 3, 0], 2);
    assert!(capture.edge_set.capacity() <= 32);
    capture.record_edge([0, 0, 0], 3);
    assert!(capture.collecting());
    assert_eq!(capture.edges.len(), 4098);
    capture.record_edge([0, 0, 1], 4);
    assert!(!capture.collecting());
    assert!(capture.edges.is_empty());
}
