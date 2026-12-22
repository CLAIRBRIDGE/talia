use super::*;

#[test]
fn two_partition_batch_refreshes_only_the_parked_writer_before_sweeping() {
    let _slabs = row_slab::test_pin::pin(0);
    use std::cmp::Reverse;
    use std::collections::{BinaryHeap, VecDeque};
    use std::mem::{size_of, size_of_val};

    with_parked_search(None, false, |search| {
        let mut shared = search.shared.lock().unwrap();
        let first = shared.graph.states.len();
        assert_eq!(first, 1);
        let folder = shared.graph.spill.as_ref().unwrap().path.clone();
        let parent = State(vec![Value::Int(0), Value::Int(0)]);
        let mut transitions = Vec::new();
        search
            .explorer
            .successors_into(search.scenario, &parent, None, &mut transitions)
            .unwrap();
        let mut buffers = Buffers::default();
        let mut first_part = None;
        let mut selected = Vec::new();
        for (t, transition) in transitions.into_iter().enumerate() {
            let key = EncodedState::encode(&transition.successor);
            assert_eq!(key.parked_heap_bytes(), 0);
            let fp = fp_word(search.seen.key_fingerprint(&key));
            let part = partition(fp);
            if first_part == Some(part) {
                continue;
            }
            let cand = Cand {
                fp,
                position: 0,
                t: t as u32,
                token: selected.len() as u64,
                key: search.seen.is_exact().then_some(key),
            };
            buffers.push(cand.clone());
            selected.push(cand);
            first_part = Some(part);
            if selected.len() == 2 {
                break;
            }
        }
        assert_eq!(selected.len(), 2);
        shared.candidate_parts.push(buffers);
        shared.candidate_guesses = 2;
        search.join_candidates(&mut shared, 0).unwrap();
        drop(shared);

        let (pass_files, run_slots) = {
            let mut files = search.seen_disk.files.lock().unwrap();
            files.cap = 1;
            files.headroom = 1;
            let cands = files.level.as_ref().unwrap();
            let segment = cands.segments.iter().flatten().next().copied().unwrap();
            let mut segments = Vec::with_capacity(4);
            segments.extend([segment; 2]);
            let pass_files = cands.owned_bytes() - cands.out.as_ref().unwrap().owned_bytes()
                + 2 * size_of::<confirm::LateFile>()
                + cands.path.with_file_name("late-000000").capacity()
                + cands.path.with_file_name("decisions-000000").capacity()
                + 2 * segments.capacity() * size_of::<Segment>();
            (pass_files, files.runs.capacity())
        };
        let mut input = level_file::LevelWriter::create(folder.join("input"), 0, false).unwrap();
        input
            .push(
                0,
                level_file::QUEUED,
                EncodedState::encode(&parent).as_bytes(),
                &mut |_| Ok(()),
            )
            .unwrap();
        let file = input.finish(&mut |_| Ok(())).unwrap();
        let mut writer = level_file::LevelWriter::create(folder.join("output"), 0, false).unwrap();
        writer
            .push(0, 0, &vec![0; level_file::BLOCK_BYTES], &mut |_| Ok(()))
            .unwrap();
        let initial_writer = writer.owned_bytes();
        let parked = file.owned_bytes();
        let level = search.seen.level_live_charge();
        level.set(parked + initial_writer);
        search.memory_limit = Some(1);
        search.sweep_ceiling = search.memory_limit;
        let outcome = search.confirm_pass(&file, &mut writer, 0, parked);
        let Err(SeenError::ConfiguredMemory { current, .. }) = outcome else {
            panic!("the completed batch must reach the configured memory refusal")
        };
        assert_eq!(writer.next_id(), first + 2);
        assert!(writer.owned_bytes() > initial_writer);
        assert_eq!(search.seen.phase_b_live_bytes(), 0);
        assert_eq!(
            search.seen_disk.files.lock().unwrap().runs.capacity(),
            run_slots
        );
        let shared = search.shared.lock().unwrap();
        assert_eq!(shared.graph.states.len(), first + 2);
        let plan = search
            .analysis
            .get()
            .expect("late checks prepared the worker plan");
        let after =
            memory::estimated_parked_graph_bytes(&shared.graph, search.seen, shared.frontier_bytes)
                + std::mem::size_of::<Search<'_, '_>>()
                + search.explorer.parked_evaluator_bytes()
                + memory::parked_thread_bytes()
                + memory::worker_label_index_bytes(&shared.labels)
                + shared.parked_vector_bytes()
                + shared.graph.prepared_metadata.worker_property_bytes
                + plan.owned_bytes()
                + search
                    .seen_disk
                    .files
                    .lock()
                    .unwrap()
                    .pending_memory_bytes();
        let mut queue = VecDeque::new();
        queue.push_back(selected[0].clone());
        let mut heap = BinaryHeap::new();
        heap.push(Reverse((0u32, 0u32, 0usize)));
        heap.push(Reverse((0u32, 1u32, 1usize)));
        let stream_count = 2;
        let phase = size_of::<Vec<blocks::SegmentReader<'_>>>()
            + size_of_val(&heap)
            + size_of::<Vec<Option<Cand>>>()
            + size_of_val(&selected)
            + stream_count
                * (size_of::<blocks::SegmentReader<'_>>()
                    + size_of::<Option<Cand>>()
                    + queue.capacity() * size_of::<Cand>())
            + heap.capacity() * size_of::<Reverse<(u32, u32, usize)>>()
            + selected.capacity() * size_of::<Cand>();
        assert_eq!(
            current,
            after + pass_files + phase,
            "each live owner at the real batch sweep"
        );
        let post = search.seen.estimated_bytes();
        drop(level);
        assert_eq!(
            post - search.seen.estimated_bytes(),
            parked + writer.owned_bytes()
        );
    });
}
