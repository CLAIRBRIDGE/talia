use super::*;

#[derive(Clone, Copy)]
pub(super) struct Known {
    pub(super) fingerprint: Fingerprint,
    pub(super) row: [u8; 16],
}

pub(super) type InitialState = (EncodedState, EncodedState, bool, Option<Known>);

pub(super) fn known(
    seen: &Visited,
    has_constraints: bool,
    key: &EncodedState,
    state: &EncodedState,
) -> Known {
    let fingerprint = seen.key_fingerprint(key);
    let row = if key == state && !has_constraints {
        super::encoding::row_bytes(fingerprint)
    } else {
        seen.longest_key.row(state)
    };
    Known { fingerprint, row }
}

pub(super) type Fingerprinter<'f> = &'f (dyn Fn(&EncodedState, &EncodedState) -> Known + Sync);

pub(super) fn encode<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    has_constraints: bool,
    symmetry: Option<&SymmetryGroup>,
    options: &Options,
    fingerprint: Option<Fingerprinter<'_>>,
    states: Vec<State<'a>>,
) -> Result<Vec<InitialState>, RuntimeError> {
    explorer.poll_stop()?;
    #[cfg(feature = "native")]
    if options.workers > 1 && states.len() >= 1024 && !options.disabled_optimizations.parallel_init
    {
        return thread::scope(|scope| {
            let chunk_size = states.len().div_ceil(options.workers);
            let encode_chunk = |chunk: &[State<'a>]| {
                explorer.with_worker_caches(|| {
                    explorer.poll_stop()?;
                    chunk
                        .iter()
                        .map(|state| {
                            encode_state(
                                explorer,
                                scenario,
                                spec,
                                has_constraints,
                                symmetry,
                                fingerprint,
                                state,
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()
                })
            };
            let handles: Vec<_> = states
                .chunks(chunk_size)
                .map(|chunk| {
                    let handle = trace::spawn_native(scope, "talia-native-init", move || {
                        encode_chunk(chunk)
                    });
                    (chunk, handle)
                })
                .collect();
            let mut initial = Vec::with_capacity(states.len());
            for (chunk, handle) in handles {
                initial.extend(match handle {
                    Some(handle) => handle
                        .join()
                        .expect("native initial-state worker finished")?,
                    None => encode_chunk(chunk)?,
                });
            }
            Ok(initial)
        });
    }
    #[cfg(not(feature = "native"))]
    let _ = options;
    states
        .into_iter()
        .map(|state| {
            encode_state(
                explorer,
                scenario,
                spec,
                has_constraints,
                symmetry,
                fingerprint,
                &state,
            )
        })
        .collect()
}

fn encode_state<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    has_constraints: bool,
    symmetry: Option<&SymmetryGroup>,
    fingerprint: Option<Fingerprinter<'_>>,
    state: &State<'a>,
) -> Result<InitialState, RuntimeError> {
    explorer.poll_work()?;
    let concrete = EncodedState::encode(state);
    let mut environment = explorer.scenario_environment(scenario)?;
    let constraint_stopped = !explorer
        .failed_constraints(spec, state, &mut environment)?
        .is_empty();
    let view_key = explorer.view_key(spec, state, &mut environment)?;
    let key = if constraint_stopped {
        symmetry.map_or_else(
            || concrete.clone(),
            |group| group.canonical_from(state, &concrete),
        )
    } else {
        view_key.unwrap_or_else(|| {
            symmetry.map_or_else(
                || concrete.clone(),
                |group| group.canonical_from(state, &concrete),
            )
        })
    };
    let key = if has_constraints {
        key.tagged(u8::from(constraint_stopped))
    } else {
        key
    };
    let known = fingerprint.map(|known| known(&key, &concrete));
    Ok((key, concrete, constraint_stopped, known))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stop_context_cancels_encoding_inside_a_chunk() {
        let source = "state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("encode.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Encode").unwrap();
        for workers in [1, 2] {
            let cancelled = AtomicBool::new(false);
            let limit = ExploreLimit {
                max_duration: Duration::from_secs(60),
                max_states: 4096,
                cancelled: &cancelled,
            };
            let options = Options {
                workers,
                ..Options::default()
            };
            let arena = ValueArena::default();
            let mut explorer = Explorer::new(&compiled.source, &checked, &arena);
            explorer.stop = Some(StopContext::new(&options, Instant::now(), Some(limit)));
            let states = vec![State(vec![Value::Int(0)]); 1024];
            let count = std::sync::atomic::AtomicUsize::new(0);
            let fingerprint = |_: &EncodedState, _: &EncodedState| {
                count.fetch_add(1, Ordering::Relaxed);
                cancelled.store(true, Ordering::Relaxed);
                Known {
                    fingerprint: Fingerprint(0, 0),
                    row: [0; 16],
                }
            };
            let failure = encode(
                &explorer,
                "main",
                "main",
                false,
                None,
                &options,
                Some(&fingerprint),
                states,
            )
            .err()
            .unwrap();
            assert_eq!(failure.stop, Some(StopCause::Cancelled));
            assert!((1..=64 * workers).contains(&count.load(Ordering::Relaxed)));
        }
    }

    fn state(values: &[u8]) -> EncodedState {
        let mut bytes = vec![values.len() as u8];
        bytes.extend_from_slice(values);
        EncodedState::from_slice(&bytes)
    }

    fn flat(parts: bool, has_constraints: bool, arity: usize) -> Visited {
        let mut seen = Visited::flat_layout(Some(4), true);
        if parts {
            seen.longest_key = Arc::new(LongestKey::for_parts(has_constraints, arity));
        }
        seen
    }

    #[test]
    fn the_known_values_are_the_ones_of_the_old_path() {
        for parts in [true, false] {
            for (has_constraints, tagged) in [(false, false), (true, true)] {
                let seen = flat(parts, has_constraints, 5);
                for values in [&[1u8, 2, 1, 2, 1][..], &[2, 2, 2, 2, 2], &[1, 1, 1, 1, 2]] {
                    let concrete = state(values);
                    let key = if tagged {
                        concrete.tagged(1)
                    } else {
                        concrete.clone()
                    };
                    let (old_fingerprint, _) = seen.insert_flat(&key, None);
                    let old_row = seen.longest_key.row(&concrete);
                    let new = known(&seen, has_constraints, &key, &concrete);
                    let name = format!(
                        "parts {parts} constraints {has_constraints} tagged {tagged} {values:?}"
                    );
                    assert_eq!(new.fingerprint, old_fingerprint, "{name}: fingerprint");
                    assert_eq!(new.row, old_row, "{name}: row");
                }
            }
        }
    }
}
