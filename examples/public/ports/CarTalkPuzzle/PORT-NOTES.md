# CarTalkPuzzle port notes

- The three models have no SPECIFICATION, INIT, NEXT or property. Each only evaluates a constant expression through `ASSUME PrintT(...)` in MC.tla (Model_1: `<<3^5 - 1, 40 + 3^4>>`; Model_2 and Model_3: `AllSolutions`). Talia requires one `init` and `step`, so the port adds `state idle` with a stuttering `step`. The ported model has one state, and the upstream distinct-state count is 0.
- The port does not reproduce the `PrintT` output. No invariant forces the compared jobs to evaluate `printed` or `all_solutions`, because the original checks no property. Use `talia eval model.tal --scenario model_1 'printed'` or `talia eval model.tal --scenario model_2 'all_solutions'` to evaluate those expressions. A compared job of Model_1 does not evaluate `all_solutions` for N=40, P=4: it checks only the placeholder state.
- Talia has no power operator, so `3^5` is written `3 * 3 * 3 * 3 * 3`.
- Talia has no operator for `[1..P -> 1..N]`, so `functions(dom, ran)` builds the same set recursively. `Break`, `IsSolution`, `AllSolutions` and `ExpandSolutions` follow CarTalkPuzzle.tla lines 56-155 as `derived`/`fn` definitions. `CHOOSE` is `pick`.
- Evaluating `all_solutions` for Model_3 (N=121, P=5) enumerates 121^5 (about 2.6e10) functions, so the evaluation is not expected to finish. The manifest result "unknown" agrees with that. The compared structural job does not evaluate `all_solutions`.
- The scenarios use the upstream spec names `model_*`. The specs are named `eval_model_*`, because spec and scenario names share a namespace.
