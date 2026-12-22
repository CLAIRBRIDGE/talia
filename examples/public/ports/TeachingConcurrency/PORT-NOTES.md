# TeachingConcurrency port notes

- `simple_regular.tal` is a standalone entry file, not loaded by `model.tal`.
  Both modules declare `x`, `y`, `pc` with different types, so loading them
  together would merge them into one state space. Validate and check each entry
  separately (`model.tal` for Simple.cfg, `simple_regular.tal` for SimpleRegular.cfg).
- The `Terminating` disjunct of `Next` (Simple.tla and SimpleRegular.tla, the
  "Terminating ==" definitions) is the stuttering action `terminating`.
- `Termination` (`<>(\A self ...)`) is defined upstream but not named in either
  .cfg, so it is not ported. The unused ASSUME `NAssump` is ported as `assume n_assump`.
- The PlusCal label strings "a", "b", "Done" are an enum `Pc`.
