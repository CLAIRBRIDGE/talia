---- MODULE FormsRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Map0 == [i \in {0} |-> 0]
Abs == INSTANCE FormsAbs WITH a <- 0, b <- 0, f <- Map0
Plain == Init /\ [][Next]_x
Fair == Init /\ [][Next]_x /\ WF_x(Next)
PIf == Abs!PIf
PCase == Abs!PCase
PIfRead == Abs!PIfRead
PCaseRead == Abs!PCaseRead
PImplies == Abs!PImplies
PAll == Abs!PAll
PReverse == Abs!PReverse
PPoint == Abs!PPoint
PComputed == Abs!PComputed
PNegated == Abs!PNegated
PLazyUse == Abs!PLazyUse
PLazyUnused == Abs!PLazyUnused
PUnchangedExpr == Abs!PUnchangedExpr
PChoice == Abs!PChoice
PFunction == Abs!PFunction
PMissing == Abs!PMissing
PInfinite == Abs!PInfinite
PDynamicExists == Abs!PDynamicExists
PErrorBranch == Abs!PErrorBranch
PErrorFirst == Abs!PErrorFirst
PFamilyState == Abs!PFamilyState
PFamilyInfinite == Abs!PFamilyInfinite
StepOnly == Abs!StepOnly
====
