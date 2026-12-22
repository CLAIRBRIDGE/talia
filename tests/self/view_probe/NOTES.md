# The view probe on the worker route (`probe.tal`)

The probe of `src/explore/view_probe.rs` (`ViewProbe::deliver`) takes the edges that
`resolve_edges_with` delivers at the end of a level, in (source, t) order, on the worker route. That order is a
protocol, so it has a model.

## What it models
- A level is expanded by workers in any order; each expansion pushes the rows (source, t) of the state to the spool.
- After the level's expansions, the resolve gives the rows to the probe one at a time, smallest (source, t) first.
- The probe skips a row whose successor is the stored state of its view value (the edge that discovered the state, or
  an edge that reaches it again). It compares any other row with the stored state: the invariant, and, while its step
  budget lasts, the invariant one step later. Each comparison that reads steps spends one unit.
- The first difference is the witness; the probe then compares nothing more.

## What it takes as given
- The numbering of the stored states in discovery order (`tests/self/seen_files/confirm.tal`), and the lookup that
  gives a row its stored state (interface I1). Here `stored[view(x)]` is that state.
- The observations themselves (`Context::observe`): two numbers stand for them, the invariant of a value and the set
  of its values one step later.

## Result (release binary of the change, `talia check tests/self/view_probe/probe.tal`)
- `protocol`: 24 states, 30 transitions in each scenario (`unsafe_view`, `safe_view`); all five invariants hold.
- `witnesses_*`: a witness, a dropped edge without a difference, and a safe run that ends are reachable.
- Mutants, each caught:
  - m1, the discovery edge is compared: `witness_is_first` and `no_budget_on_kept` fail (the budget is gone before
    the step-only difference; the witness is another edge).
  - m2, the last difference replaces the witness: `witness_is_first` fails.
  - m3, any order of delivery (1,534 states): `witness_is_first` and `delivered_in_order` fail.

The budget (2 here, 4096 in the code) is the only reason that skipping the discovery edge matters: such an edge never
differs, so comparing it changes the witness only through the budget.
