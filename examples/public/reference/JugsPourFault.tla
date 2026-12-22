------------------------- MODULE JugsPourFault -------------------------
EXTENDS DieHard

\* Deliberate local control: replace the small-to-big action's capacity
\* with six. Keep the independent reference's destination/remainder form.
FaultySmallToBig == /\ big' = Min(big + small, 6)
                   /\ small' = small - (big' - big)

FaultyNext == \/ FillSmallJug
             \/ FillBigJug
             \/ EmptySmallJug
             \/ EmptyBigJug
             \/ FaultySmallToBig
             \/ BigToSmall

FaultySpec == Init /\ [][FaultyNext]_<<big, small>>
========================================================================
