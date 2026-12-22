---- MODULE NoneTwo ----
\* A rule of the import: one
\* constant Undefined beside a cfg set of model values (Node) AND beside a set of
\* another kind (strings) is the None of each Option type, as in FlashProtocol.
EXTENDS Naturals
CONSTANT Node, Undefined
VARIABLE owner, cmd
TypeOK == /\ owner \in Node \cup {Undefined}
          /\ cmd \in {"rd", "wr"} \cup {Undefined}
Init == owner = Undefined /\ cmd = Undefined
Take(n) == owner = Undefined /\ owner' = n /\ cmd' = "rd"
Give == owner # Undefined /\ owner' = Undefined /\ cmd' = IF cmd = "rd" THEN "wr" ELSE Undefined
Next == (\E n \in Node : Take(n)) \/ Give
Held == owner = Undefined \/ owner \in Node
====
