---- MODULE FormsAbs ----
EXTENDS Naturals
VARIABLES a, b, f
IfA == IF a = 0 THEN a' = 1 ELSE a' = 0
CaseA == CASE a = 0 -> a' = 1 [] OTHER -> a' = 0
IfRead == IF a' = 0 THEN a' = 1 ELSE a' = 0
CaseRead == CASE a' = 0 -> a' = 1 [] OTHER -> a' = 0
Implies == (a = 0) => (a' = 1)
AllA == \A k \in {0} : a' = 1
Reverse == 1 = a'
Point == f'[0] = 1
Computed == (a+b)' = 0
Negated == ~(a' = 1)
LazyUse == LET K == a' IN a' = 1 /\ b' = K
LazyUnused == LET K == 1 \div 0 IN a' = 1
UnchangedExpr == UNCHANGED (a+b)
Choice == a' = (CHOOSE k \in {0,1} : k = 1)
FA[k \in {0}] == a' = 1
FunctionAction == FA[0]
Missing == a' = 1
Infinite == a' \in Nat
D == IF a = 0 THEN {} ELSE {0}
DynamicExists == \E k \in D : a' = k
ErrorLaterBranch == (a' = 1) \/ (a' = 1 \div 0)
ErrorFirstRhs == a' = 1 \div 0 /\ FALSE
PIf == WF_a(IfA)
PCase == WF_a(CaseA)
PIfRead == WF_a(IfRead)
PCaseRead == WF_a(CaseRead)
PImplies == WF_a(Implies)
PAll == WF_a(AllA)
PReverse == WF_a(Reverse)
PPoint == WF_f(Point)
PComputed == WF_a(Computed)
PNegated == WF_a(Negated)
PLazyUse == WF_<<a,b>>(LazyUse)
PLazyUnused == WF_a(LazyUnused)
PUnchangedExpr == WF_a(UnchangedExpr)
PChoice == WF_a(Choice)
PFunction == WF_a(FunctionAction)
PMissing == WF_<<a,b>>(Missing)
PInfinite == WF_a(Infinite)
PDynamicExists == WF_a(DynamicExists)
PErrorBranch == WF_a(ErrorLaterBranch)
PErrorFirst == WF_a(ErrorFirstRhs)
PFamilyState == \A k \in D : WF_a(a' = k)
PFamilyInfinite == \A k \in Nat : WF_a(a' = k)
StepOnly == []<><<ErrorLaterBranch>>_a
====
