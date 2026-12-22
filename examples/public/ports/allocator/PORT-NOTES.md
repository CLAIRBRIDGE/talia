# allocator port notes

## Model values are integers (deviation)

`Clients = {c1,c2,c3}` and `Resources = {r1,r2}` are the integer sets `{1,2,3}` and `{1,2}`
(AllocatorImplementation.cfg, AllocatorRefinement.cfg, SchedulingAllocator.cfg and
SimpleAllocator.cfg lines 1-3 of each). The meaning is the same (distinct uninterpreted
constants, and no .cfg uses `SYMMETRY`), but they are not enum constructors. The port needs a mapped
instance (`inst ... maps`, for `Sched!Allocator` in AllocatorImplementation.tla lines 163-165 and
`Simple!SimpleAllocator` in AllocatorRefinement.tla lines 8-9). A small mapped instance whose module declares an enum
type, with an action parameter of that type, checks (`talia check`: "2 states, 2 transitions", `a.main holds`).
The port keeps its integers. A module type parameter used by an action parameter, and the allocator with enum
constants, were not run.

## Structure

- `simple_allocator.tal`, `scheduling_allocator.tal`: the modules SimpleAllocator and
  SchedulingAllocator (state, init, actions, step, fairness spec). Entries instantiate them.
- `mc_simple_allocator.tal`, `mc_scheduling_allocator.tal`: SimpleAllocator.cfg and
  SchedulingAllocator.cfg (their properties are written on the instance).
- `allocator_refinement.tal`: AllocatorRefinement.cfg; `refines simple` is
  `PROPERTY SimpleAllocator`.
- `model.tal`: AllocatorImplementation.cfg; `refines sched_alloc` is `PROPERTY SchedAllocator`.

## Fair actions

The port expresses TLA+ fairness over `\E S : Allocate(c, S)`, `Return(c, alloc[c])` (and its guarded forms)
with extra actions `allocate_some(c)`, `return_all(c)`, `return_satisfied(c)`,
`return_held(c)`. Each is a choice that another action already offers (`allocate(c, s)` for some
`s`, `return(c, s)` with `s = alloc[c]`), so the transition relation and the reachable states are
unchanged. The extra actions exist only so that `fair` names the same transitions as the WF/SF conditions
(SimpleAllocator.tla lines 70-72, SchedulingAllocator.tla lines 125-127, AllocatorImplementation.tla
lines 128-135).

## Other differences

- Sequences are zero-based, so the schedule index `i` of `Allocate` and the bounds `1..i-1` of
  `PrevResources` and `AllocatorInvariant` become `0..(sched.size - 1)` and `0..(i - 1)`.
  `Drop(sched, i)` is `list.remove_at(sched, i)`. `PermSeqs` is `list.permutations`.
- `sched \in Seq(Clients)` (SchedulingAllocator.tla line 33) is the list element type
  `List(Int)` plus `list.to_set(sched) subseteq clients`.
- `Messages` is a message type `Message` with the constructors `Request`, `Allocate`, `Return`
  (the `type` field) and fields `clt`, `rsrc`. `network \in SUBSET Messages` is the check that
  every message uses a known client and a subset of the resources.
- No .cfg checks the `THEOREM` statements or the commented-out PROPERTIES of AllocatorImplementation.cfg
  (`ClientsWillReturn InfOftenSatisfied`, `ClientsWillObtain`), and they are
  not ported. Only commented-out `SYMMETRY` lines use the `Symmetry` operators.
- The `fair r_req` / `fair r_alloc` / `fair r_ret` clauses cover `\A m \in Messages` through the
  step. The step chooses `m` from the constant set `messages`, and each action requires
  `m in network`, which gives the same transitions as `\E m \in network`. A `fair` clause infers
  its domain from the step, and that domain cannot read state.
