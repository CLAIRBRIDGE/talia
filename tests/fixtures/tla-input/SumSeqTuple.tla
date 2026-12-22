---- MODULE SumSeqTuple ----
\* A sum by kind whose payloads are a sequence and a tuple: in TLA+ <<1, 1>> is
\* also Append(<<1>>, 1), so both constructors could claim one value. TLC
\* 1.7.4: 1 distinct state, Inv holds. Before the declaration check the import
\* wrote P((1, 1)) and L([1, 1]): 2 states, Inv violated. Refused at the
\* declaration.
EXTENDS Sequences
\* @talia type T = L(List(Int)) | P((Int, Int)) by kind
\* @talia: T
VARIABLE x
\* @talia: List(Int)
VARIABLE y
Init == x = <<1, 1>> /\ y = <<1>>
Next == x' = Append(y, 1) /\ y' = y
Inv == x = <<1, 1>>
====
