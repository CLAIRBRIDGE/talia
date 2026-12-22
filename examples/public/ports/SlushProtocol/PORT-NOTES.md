# SlushProtocol port notes

- `pick` (the TLA+ state variable `pick`) is named `picked`, because `pick` is a Talia keyword (`pick s`).
- `NoColor == CHOOSE c : c \notin Color` is the enum constructor `NoColor` of type `Color`. The set `Color` is the const `colors` (`Red`, `Blue`).
- `NoMessage == CHOOSE m : m \notin Message` (Slush.tla, and `NoMessage = NoMessage` in each .cfg) is not ported, because nothing in Init, Next or TypeInvariant uses it.
- The `Termination` temporal property (Slush.tla, `Termination == <>(\A self \in ProcSet: pc[self] = "Done")`) is not named in any .cfg, so it is not ported.
- The PlusCal translation's `TallyQueryReplies` writes `pick' = pick` when neither tally reaches the threshold. The port writes this as `picked'[host] = ... else picked[host]`, which gives the same next state.
- All model values (nodes, loop and query processes, "ClientRequest") are constructors of one enum `Id`, so `HostMapping` keeps its upstream shape `Set(Set(Id))`.
