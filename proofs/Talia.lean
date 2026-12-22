import Talia.Core
import Talia.Frame
import Talia.Instance
import Talia.Assert
import Talia.View
import Talia.Fairness
import Talia.Verdict
import Talia.Enabled
import Talia.Alone
import Talia.Scope
import Talia.ModelValues
import Talia.Lasso
import Talia.TemporalRead
import Talia.MapForm
import Talia.FiniteKeys
import Talia.FixedDomain
import Talia.FixedDomainBatch
import Talia.ContextDefinitions
import Talia.ContextPlaces
import Talia.EncoderSimplifications
import Talia.TupleKeys
import Talia.SetKeys
import Talia.MappedAssertBounded
import Talia.InductiveFrame
import Talia.ValueProducers
import Talia.SetCovers
import Talia.SetCoverJobs
import Talia.JointCovers
import Talia.ApalacheFixedKeys
import Talia.AloneCheck
import Talia.AssertDomain
import Talia.NestedAssert
import Talia.ReachTraces
import Talia.ScopeStable
import Talia.WriterFrame
import Talia.Ref.Theorems
import Talia.Ref.Bad
import Talia.Ref.System
import Talia.Ref.Review
import Talia.Ref.Range
import Talia.Ref.Jobs
import Talia.Ref.Act
import Talia.Ref.Depth
import Talia.Ref.DepthS1
import Talia.Ref.DepthRun
import Talia.Ref.ActDepth
import Talia.Ref.Parts
import Talia.Ref.Units
import Talia.Ref.Stage2
import Talia.Ref.Walk
import Talia.Ref.WalkTerm
import Talia.Ref.Stage2Props
import Talia.Ref.Named
import Talia.Ref.EntryAct
import Talia.Ref.ActO
import Talia.Ref.Owner
import Talia.Ref.OwnerAct
import Talia.Ref.Stage2Jobs
import Talia.Ref.TemporalBad
import Talia.Ref.OnCheck
import Talia.Ref.Unreachable
import Talia.Ref.TemporalCheck
import Talia.Ref.TraceCheck
import Talia.Ref.Select
import Talia.Ref.Values
import Talia.Ref.ReadRules
import Talia.Ref.MapInit
import Talia.Search.SlotBloom
import Talia.Search.CanonicalKey
import Talia.Search.FlatTable
import Talia.Search.LiveSearch
import Talia.Search.LiveToday
import Talia.Search.LiveRoot
import Talia.Search.LiveLasso
import Talia.Search.DiscoveryOrder
import Talia.Search.DiscoveryOrderRun
import Talia.Search.ErrorStop
import Talia.Search.SeenMove

/-! The Talia proof library: the shared definitions (`Talia/Core.lean`) and one file per rule.
`lake build` builds it; `scripts/lean/check_lean_talia.py` checks it with its false variants.
The rules on the core: view safety (`Talia/View.lean`, `scripts/lean/check_lean_view.py`) and the
fairness reference (`Talia/Fairness.lean`, `scripts/lean/check_lean_fairness.py`). The programs
`Talia/Fairness/Cases.lean` and `Talia/Fairness/Symmetry.lean` each declare `main`, so this
file does not import them; the lakefile builds them too. `Talia/Ref/` is the runnable
reference for a module and for `inst`: its syntax, its meaning and its theorems
are imported here, and so is the model of the rewrite of the checker with its theorems
(`Talia/Ref/Flatten.lean` to `Talia/Ref/Bad.lean`; stage S2,
`Talia/Ref/Temporal.lean` and `Talia/Ref/TemporalBad.lean`; the kernel facts on
`check` of concrete projects, `Talia/Ref/OnCheck.lean` and `Talia/Ref/TemporalCheck.lean`; the check of a
given safety trace, `Talia/Ref/TraceCheck.lean`; the project of one spec and one
scenario, `Talia/Ref/Select.lean`; Boolean states, enum cases and the values
of a trace, `Talia/Ref/Values.lean`; the two rules of the language that the
reader applies, `Talia/Ref/ReadRules.lean`; fixed-key map expansion and initialization,
`Talia/Ref/MapInit.lean`); its readers and its program (`Talia/Ref/Read.lean`,
`Talia/Ref/TraceRead.lean`, `Talia/Ref/Main.lean`, the executable `talia-ref`) are not. `Talia/Search/SlotBloom.lean` proves the algorithm of the
slot Bloom filter of the disk tier; nothing of it is built in the product yet.
`Talia/Search/LiveSearch.lean`, `LiveToday.lean`, `LiveRoot.lean` and `LiveLasso.lean` prove the liveness cycle
search without the product in RAM (the specification of the search on disk) against today's check. -/
