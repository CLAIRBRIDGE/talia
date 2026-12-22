# Talia GameOfLife port notes

This is a port of `GameOfLife.tla` and `GameOfLife.cfg` at the commit in `port.json`.
The cfg sets N=4, checks TypeOK and uses Spec. There is no fairness, constraint,
VIEW or symmetry. All 65,536 Boolean grids are initial states.

Init uses `boolean_grids`, the structural recursion over keys. The TLC emitter
recognizes the exact Boolean-map recursion and emits `[keys -> BOOLEAN]`. It
keeps the original translation for near matches and for Apalache. The native
port keeps its checked recursion.

`score` counts the live points in the eight-neighbor set. The original Sum
adds one for each live, in-bounds point and zero otherwise. Finite-set
cardinality gives the same value. Neighbors of Pos lie in 0..N+1, so >=1
matches the original nonzero border test. Coordinates stay 1..N. Tuple
projections are zero-based. Initialization, TypeOK and the transition rule
keep their original meanings. The port has no recursive sum: `score` is the size of a
filtered set.

The native check of `model.tal` finishes with 65,536 states and 65,536 transitions, and `type_ok` holds. A count
over all grids cannot validate Next.
