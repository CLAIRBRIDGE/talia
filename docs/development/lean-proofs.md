# When to update a Lean proof

Suppose a change to the checker makes a previously valid step fail an invariant. Which
answer should Lean give?

If the rule changed, update the definition and the proofs that use it. If Lean already gives
the intended answer, keep the rule and turn that step into a regression test for Rust.

## Decide what needs to change

| What changed? | What to do |
| --- | --- |
| A language rule, such as when a step counts toward fairness | Change the shared definition first. Recheck the theorems that use it and update the reference checker where it implements the rule. |
| An optimization now discards more steps | Check that the proof still covers every discarded step. If it doesn't, extend the proof or narrow the optimization. Include a case where the assumption fails. |
| A new guarantee, such as which verdicts a stopped search can return | State the claim and its limits. Extend the relevant model and prove the claim if the existing theorems do not cover it. |
| A Rust fix or a faster implementation of the same rule | Name the theorem that still applies. Test the changed code against a small model and compare with the reference where it supports the case. |
| Only wording, styling or build plumbing | Run the relevant tests. No Lean change is needed. |

If you cannot find a theorem that covers the case, say what is missing in the pull request.
A passing example tells you what happened on that input. A theorem tells you what follows
whenever its assumptions hold.

## Follow one rule through the library

Two counters, `a` and `b`, start at zero. Every step increments one of them. The step invariant
`a.grows` says that the new value of `a` must exceed its old value. What happens when only `b` moves?

| Step | Did `a` change? | Does `a.grows` pass? |
| --- | --- | --- |
| `(0, 0) → (1, 0)` | Yes | Yes, 1 exceeds 0. |
| `(0, 0) → (0, 1)` | No | Yes, the step leaves `a` alone. |

The second row explains why the **frame** matters. An instance's step invariant applies when
that instance changes. Checking `a' > a` on every step of the whole system would reject the
second row.

[`Talia.Core`](../../proofs/Talia/Core.lean) defines a system (`Sys`) by its initial states
and the steps it allows. Both counters belong to one system. The rule `framed` lets a
proof focus on one counter. Plain and indexed instances share the same lemma.

```text
framed
└─ framed_iff
   └─ framed_of_cell
      ├─ P2_plain
      └─ G4_of_cell
```

[`framed_iff`](../../proofs/Talia/Frame.lean) says exactly which steps to check.
`framed_of_cell` lets you reuse a proof about a counter in isolation if each initial
observation is valid and every change to the counter is a step it could take on its own.
[`G4_of_cell`](../../proofs/Talia/Instance.lean) applies that argument to each index.

There is another place to look. When the reference checker flattens an instance, it writes
the frame into the formula as `unchanged || P`. The proof of that rewrite,
[`step_invariant_copy`](../../proofs/Talia/Ref/Frame.lean), does not depend on `Talia.framed`.
It can still compile after the shared rule changes. Review the rewrite and the
[Rust test for the two counters](../../tests/it/modules/instance_jobs.rs) together.

## Find the affected proofs

Start with the definitions in [`Core.lean`](../../proofs/Talia/Core.lean) and the modules
that build on them. Reuse the existing state, step, job and trace definitions. If a concept
is missing, add it to the library where other rules can use it.

With the [pinned Lean toolchain](../../proofs/lean-toolchain) on your path, run this from the
repository root. Replace `Talia.framed` with the definition, assumption or lemma you changed.

```sh
python3 -B scripts/lean/lean_dependents.py Talia.framed
```

The command compiles the library and follows references in theorem statements and proof
terms. It cannot find an independent definition of the same idea. Check these places too.

| If you change | Also inspect |
| --- | --- |
| A language rule or a trace the checker accepts | [Reference semantics](../../proofs/Talia/Ref/Sem.lean), [trace replay](../../proofs/Talia/Ref/TraceCheck.lean) and [certification tests](../../tests/it/certificate/reference/tool_lean.rs) |
| Fairness or liveness | [Fairness proofs](../../proofs/Talia/Fairness.lean), [cycle search](../../proofs/Talia/Search/LiveSearch.lean) and [fairness cases](../../tests/it/modules/fair_matrix.rs) |
| Search order or stopping | [Discovery order](../../proofs/Talia/Search/DiscoveryOrder.lean), the separate [stopped search model](../../proofs/Talia/Search/StopVerdict.lean) and the [stop protocol](../../tests/self/stops/stops.tal) |
| A TLA+ rewrite or scalar translation | [Emitter semantics](../../proofs/emitter/Semantics.lean) or [translation certificates](../../proofs/translation/ScalarCertificate.lean) |

## Check the proof and the implementation

Run the checks for the part you changed. A Lean proof covers the model it states.
Use a Rust regression test to check that the implementation follows the same rule.

| Check | Command from the repository root |
| --- | --- |
| Compile the library while editing | `(cd proofs && lake build)` |
| Check the library's axioms and deliberately broken variants | `just test-unit lean_talia` |
| Test the two counters in Rust | `just test-unit modules` |
| Compare emitter rules with TLC | `just test-unit emitter_rules` |

For reference and certificate tests, build the reference executable first. Requiring tools
makes a missing executable fail the run instead of silently skipping a comparison.

```sh
ref=$(bash scripts/lean/build_talia_ref.sh) &&
  TALIA_REF_BIN="$ref" TALIA_REQUIRE_TOOLS=1 just test-unit certificate:tool_lean
```

In the pull request, name the rule, the affected theorems and the test that distinguishes
the two behaviors. If you kept the proofs unchanged, explain why their assumptions still
hold. List any part you could only test. See [Lean certification](../reference/certification.md)
for what users can check on an individual model.
