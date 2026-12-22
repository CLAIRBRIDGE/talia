-------------------------- MODULE JugsOverflow --------------------------
EXTENDS DieHard
Overflow == /\ big' = 6
            /\ UNCHANGED small
FaultyNext == Next \/ Overflow
FaultySpec == Init /\ [][FaultyNext]_<<big, small>>
========================================================================
