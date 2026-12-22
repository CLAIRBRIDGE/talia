use super::*;
use crate::spec_trace::spec_step;

pub(super) enum Claim {
    Entry(Arc<visited::SeenEntry>),
    Flat { won: bool, id: Option<u32> },
    Seen,
    Guess,
    GuessNo,
}

pub(super) struct Prepared<'a> {
    pub transition: Transition<'a>,
    pub encoded: Option<EncodedState>,
    pub key: Option<EncodedState>,
    pub raw_len: usize,
    pub claim: Claim,
    pub fingerprint: Fingerprint,
    pub raw_fingerprint: Option<Fingerprint>,
    pub held: bool,
    pub action_stopped: bool,
    pub stopped: bool,
    pub failed_constraints: Vec<String>,
}

pub(super) struct Classified<'a> {
    pub transition: Transition<'a>,
    pub encoded: EncodedState,
    pub key: EncodedState,
    raw_fingerprint: Option<Fingerprint>,
    memo_key: Option<Fingerprint>,
    pub action_stopped: bool,
    pub stopped: bool,
    pub failed_constraints: Vec<String>,
}

pub(super) fn classify<'a>(
    search: &Search<'_, 'a>,
    before: &State<'a>,
    transition: Transition<'a>,
    environment: &mut Environment<'a>,
    bytes: &mut Vec<u8>,
) -> Result<Classified<'a>, RuntimeError> {
    classify_with_memo(search, before, transition, environment, bytes, None)
}

fn classify_with_memo<'a>(
    search: &Search<'_, 'a>,
    before: &State<'a>,
    transition: Transition<'a>,
    environment: &mut Environment<'a>,
    bytes: &mut Vec<u8>,
    memo: Option<&mut encoding::parts::Memo>,
) -> Result<Classified<'a>, RuntimeError> {
    let explorer = search.explorer;
    let state = &transition.successor;
    let action_stopped = search.has_action_constraints
        && !explorer.action_constraint_allows(search.spec, before, state, environment)?;
    let (encoded, parts) = if let Some(memo) = memo {
        let counts = search.seen.longest_key.parts().expect("D2 search");
        let (encoded, parts) = memo.encode(
            state,
            search.has_constraints,
            explorer.arena,
            bytes,
            |i, len| counts.note_field(i, len),
        );
        (encoded, Some(parts))
    } else if search.has_constraints {
        (EncodedState::encode_tagged_reusing(state, bytes), None)
    } else {
        (EncodedState::encode_reusing(state, bytes), None)
    };
    let classified = if search.classifies {
        explorer.classify_successor(
            search.scenario,
            search.spec,
            state,
            &encoded,
            action_stopped,
            search.symmetry,
            environment,
        )?
    } else {
        crate::count!(successor_classifications);
        crate::explore::successor::Classification::unclassified()
    };
    let failed_constraints = classified.failed.clone();
    let stopped = action_stopped || !failed_constraints.is_empty();
    let raw_fingerprint = parts.as_ref().map(|parts| parts.finish(0));
    let memo_key = parts.as_ref().and_then(|parts| {
        classified.uses_raw(stopped).then(|| {
            if search.has_constraints && stopped {
                parts.finish(1)
            } else {
                raw_fingerprint.expect("raw D2 fingerprint")
            }
        })
    });
    let key = classified.key(&encoded, stopped);
    let key = if search.has_constraints {
        key.tagged(u8::from(stopped))
    } else {
        key
    };
    Ok(Classified {
        transition,
        encoded,
        key,
        raw_fingerprint,
        memo_key,
        action_stopped,
        stopped,
        failed_constraints,
    })
}

pub(super) fn prepare<'a>(
    search: &Search<'_, 'a>,
    filter: Option<&seen::ChunkFilter>,
    before: &State<'a>,
    transition: Transition<'a>,
    environment: &mut Environment<'a>,
    bytes: &mut Vec<u8>,
    memo: Option<&mut encoding::parts::Memo>,
    deferred: bool,
) -> Result<Option<Prepared<'a>>, RuntimeError> {
    let explorer = search.explorer;
    #[cfg(test)]
    if search
        .options
        .cancel_claim_at
        .as_ref()
        .is_some_and(|count| count.fetch_sub(1, std::sync::atomic::Ordering::Relaxed) == 1)
    {
        return Ok(None);
    }
    if deferred {
        return prepare_deferred(
            search,
            filter,
            before,
            transition,
            environment,
            bytes,
            memo.expect("deferred encoding uses a memo"),
        );
    }
    let Classified {
        transition,
        encoded,
        key,
        raw_fingerprint,
        memo_key,
        action_stopped,
        stopped,
        failed_constraints,
    } = classify_with_memo(search, before, transition, environment, bytes, memo)?;
    spec_step!(
        "worker_search_expand",
        exit = false,
        target = fingerprint(encoded.as_bytes()).0,
    );
    let (claim, fingerprint, held) = if search.seen_disk.is_on() {
        let fingerprint = memo_key.unwrap_or_else(|| search.seen.key_fingerprint(&key));
        search.seen.longest_key.note(&key);
        let claim = disk_claim(search, filter, fingerprint, Some(&key));
        (claim, fingerprint, false)
    } else if search.seen.is_flat() {
        if search.claim_ids() {
            let (fingerprint, claimed) = if let Some(fp) = memo_key {
                search.seen.longest_key.note(&key);
                (
                    fp,
                    search.with_claim_id(|take_id| search.seen.flat_insert_with_id(fp, take_id)),
                )
            } else {
                search.with_claim_id(|take_id| search.seen.insert_flat_with_id(&key, None, take_id))
            };
            let Some((won, id)) = claimed else {
                if !search.stop_due() {
                    search.stop_at_limit();
                }
                return Ok(None);
            };
            (Claim::Flat { won, id: Some(id) }, fingerprint, false)
        } else {
            let (fingerprint, won) = if let Some(fp) = memo_key {
                search.seen.longest_key.note(&key);
                (fp, search.seen.flat_insert(fp))
            } else {
                search.seen.insert_flat(&key, None)
            };
            (Claim::Flat { won, id: None }, fingerprint, false)
        }
    } else {
        let claimed = if search.claim_ids() {
            search.with_claim_id(|take_id| {
                search
                    .seen
                    .claim_with_id_until(&key, &|| search.stop_due(), take_id)
            })
        } else {
            search
                .seen
                .claim_with_fingerprint_until(&key, &|| search.stop_due())
        }
        .map_err(|error| engine_error(explorer, error))?;
        let Some((claim, fingerprint, held)) = claimed else {
            if search.claim_ids() && !search.stop_due() {
                search.stop_at_limit();
            }
            return Ok(None);
        };
        (Claim::Entry(claim), fingerprint, held)
    };
    let flat_kept = !stopped && matches!(claim, Claim::Flat { won: true, .. });
    let key = if held { key.settled() } else { key };
    let encoded = if held || flat_kept {
        encoded.settled()
    } else {
        encoded
    };
    Ok(Some(Prepared {
        transition,
        raw_len: encoded.as_bytes().len(),
        encoded: Some(encoded),
        key: Some(key),
        claim,
        fingerprint,
        raw_fingerprint,
        held,
        action_stopped,
        stopped,
        failed_constraints,
    }))
}

fn prepare_deferred<'a>(
    search: &Search<'_, 'a>,
    filter: Option<&seen::ChunkFilter>,
    before: &State<'a>,
    transition: Transition<'a>,
    environment: &mut Environment<'a>,
    bytes: &mut Vec<u8>,
    memo: &mut encoding::parts::Memo,
) -> Result<Option<Prepared<'a>>, RuntimeError> {
    let explorer = search.explorer;
    let state = &transition.successor;
    let action_stopped = search.has_action_constraints
        && !explorer.action_constraint_allows(search.spec, before, state, environment)?;
    let counts = search.seen.longest_key.parts().expect("D2 search");
    let (parts, raw_len) = memo.defer(state, explorer.arena, bytes, |i, len| {
        counts.note_field(i, len)
    });
    let raw = parts.finish(0);
    crate::count!(successor_classifications);
    let failed_constraints = if search.classifies {
        if explorer.no_classification_cache {
            explorer.failed_constraints(search.spec, state, environment)?
        } else {
            memo.classify(raw, || {
                explorer.failed_constraints(search.spec, state, environment)
            })?
        }
    } else {
        Vec::new()
    };
    let stopped = action_stopped || !failed_constraints.is_empty();
    let fingerprint = if stopped { parts.finish(1) } else { raw };
    search
        .seen
        .longest_key
        .note_len(raw_len + usize::from(search.has_constraints));
    let claim = if search.seen_disk.is_on() {
        disk_claim(search, filter, fingerprint, None)
    } else {
        if search.claim_ids() {
            match search
                .with_claim_id(|take_id| search.seen.flat_insert_with_id(fingerprint, take_id))
            {
                Some((won, id)) => Claim::Flat { won, id: Some(id) },
                None => {
                    if !search.stop_due() {
                        search.stop_at_limit();
                    }
                    return Ok(None);
                }
            }
        } else {
            Claim::Flat {
                won: search.seen.flat_insert(fingerprint),
                id: None,
            }
        }
    };
    Ok(Some(Prepared {
        transition,
        encoded: None,
        key: None,
        raw_len,
        claim,
        fingerprint,
        raw_fingerprint: Some(raw),
        held: false,
        action_stopped,
        stopped,
        failed_constraints,
    }))
}

fn disk_claim(
    search: &Search<'_, '_>,
    filter: Option<&seen::ChunkFilter>,
    fingerprint: Fingerprint,
    key: Option<&EncodedState>,
) -> Claim {
    let check_at_claim = !search.options.disabled_optimizations.candidate_dedupe
        && filter.is_some_and(|f| f.excludes(seen::fp_word(fingerprint)))
        && !seen::fault_now("discovery-force-maybe");
    if check_at_claim {
        Claim::GuessNo
    } else if key.map_or_else(
        || search.seen.flat_recent_holds(fingerprint),
        |key| search.recent_holds(fingerprint, key),
    ) {
        Claim::Seen
    } else {
        Claim::Guess
    }
}
