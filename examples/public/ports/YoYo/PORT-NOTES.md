# YoYo port notes

Entries: `model.tal` (MCYoYoNoPruning.cfg), `yo_yo_pruning.tal` (MCYoYoPruning.cfg),
`yo_yo_all_graphs.tal` (YoYoAllGraphs.cfg). Each is self-contained because a project has one
`init` and one `step`. The MC modules' `Nodes`/`Edges` definitions (no cfg constants) are
`const`s. YoYoAllGraphs' cfg constant `N` is the param `n_nodes`.

## Deliberate differences (same meaning)

1. `\E keep \in {f \in [valsRcvd -> incoming[n]] : \A v \in valsRcvd : f[v] \in senders(v)}`
   (YoYoPruning.tla lines 168-170, same in YoYoAllGraphs.tla) is `choose keep in
   keep_choices(vals_rcvd, senders)`, where `keep_choices` builds the product of `senders(v)`
   over the values directly. Since `senders(v)` is a subset of `incoming[n]`, this is the same set
   of functions. `keep_choices` uses direct recursion, which Apalache and Z3 do not support yet.
2. `valSent(m) == (CHOOSE msg \in downMsgs : msg.sndr = m).val` is `pick` over the values of
   the down messages from `m`. `TypeOK` allows one down message per sender, so `pick` gives the same value.
3. `Min` is `set.min`, `Messages` membership is the typed message constructors plus the `msg_in_nodes`
   conjunct of `TypeOK`, and the string tags are enums (`Phase`, `Reply`, `Kind`).
4. `WF_vars(Next)` is `fair yoyo_next`, the group of all `Down(n)`/`Up(n)` instances.

## Not ported

`NoNewSource` is not checked by MCYoYoPruning.cfg (commented out there: it fails for the small graph)
or YoYoAllGraphs.cfg, so it is only in `model.tal`. `MoreThanOneSource` is defined upstream but no cfg checks it.
