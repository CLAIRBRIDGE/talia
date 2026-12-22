----------------------- MODULE HandshakeFault -----------------------
\* Deliberate fault: ProducerStep may run without p = c.
EXTENDS Naturals
VARIABLES p, c, x
vars == <<p, c, x>>
Init == /\ p = 0 /\ c = 0 /\ x = FALSE
ProducerStep == /\ x' = TRUE
                /\ p' = (p + 1) % 2
                /\ c' = c
ConsumerStep == /\ p # c
                /\ x' = FALSE
                /\ c' = (c + 1) % 2
                /\ p' = p
Next == ProducerStep \/ ConsumerStep
Spec == Init /\ [][Next]_vars
Inv == (p \in {0, 1}) /\ (c \in {0, 1}) /\ (x \in BOOLEAN)
PayloadMatchesPhase == (x = (p # c))
ConsumerRan == (c = 1)
EventuallyConsumer == <>ConsumerRan
=====================================================================
