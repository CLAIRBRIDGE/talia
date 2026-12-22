import Updates

namespace Talia.BooleanConformance

structure Snapshot where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Repr

def asState (snapshot : Snapshot) : State Cell Bool
  | .x => snapshot.x
  | .y => snapshot.y
  | .untouched => snapshot.z

def asSnapshot (state : State Cell Bool) : Snapshot :=
  ⟨state .x, state .y, state .untouched⟩

def inputs : List Snapshot :=
  [⟨false, false, true⟩, ⟨false, true, true⟩,
   ⟨true, false, true⟩, ⟨true, true, true⟩]

-- Four distinct required edges plus a length of four leave no room for extra
-- edges. The observed edges come from TLC, not the Python expected-state oracle.
def conforms (updates : Updates Cell Bool) (observed : List (Snapshot × Snapshot)) : Bool :=
  observed.length == inputs.length && inputs.all (fun before =>
    observed.contains (before, asSnapshot (applyUpdates updates (asState before))))

end Talia.BooleanConformance
