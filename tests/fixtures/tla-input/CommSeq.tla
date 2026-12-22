-------------------------------- MODULE CommSeq --------------------------------
(* Rows of the community table with their edges:                              *)
(* SequencesExt IsPrefix, IsStrictPrefix, RemoveAt, ToSet, BoundedSeq, SeqOf,  *)
(* LongestCommonPrefix;                                                       *)
(* FiniteSetsExt Max, Min; Functions Range on a sequence.                    *)
EXTENDS Naturals, Integers, Sequences, FiniteSets, SequencesExt, FiniteSetsExt, Functions
VARIABLE s
Init == s = <<>>
Next == Len(s) < 3 /\ \E v \in {1, 2} : s' = Append(s, v)
Prefix == /\ IsPrefix(<<>>, s) /\ IsPrefix(s, s) /\ ~IsStrictPrefix(s, s)
          /\ IsStrictPrefix(s, s \o <<3>>) /\ ~IsPrefix(s \o <<3>>, s)
          /\ (Len(s) > 0 => IsStrictPrefix(SubSeq(s, 1, Len(s) - 1), s)
                            /\ ~IsPrefix(<<3>>, s))
Removal == /\ RemoveAt(s, 0) = s
          /\ RemoveAt(s, Len(s) + 1) = s
          /\ \A i \in 1..Len(s) : RemoveAt(s, i) = SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))
Sets == /\ ToSet(s) = Range(s)
        /\ ToSet(s) = {s[i] : i \in DOMAIN s}
        /\ (s # <<>> => Max(ToSet(s)) \in ToSet(s) /\ Min(ToSet(s)) <= Max(ToSet(s)))
        /\ Max({3, -1, 2}) = 3 /\ Min({3, -1, 2}) = -1
Bounded == /\ BoundedSeq({1, 2}, Len(s)) = SeqOf({1, 2}, Len(s))
           /\ Cardinality(BoundedSeq({1, 2}, Len(s))) = 2 ^ (Len(s) + 1) - 1
           /\ SeqOf({1}, -1) = {}
           /\ <<>> \in SeqOf({1, 2}, 0)
Common == /\ LongestCommonPrefix({s}) = s
          /\ LongestCommonPrefix({s, s \o <<1>>, s \o <<2>>}) = s
          /\ LongestCommonPrefix({<<1, 2>>, <<1>>, s \o <<3>>}) = IF s = <<>> THEN <<>> ELSE IF s[1] = 1 THEN <<1>> ELSE <<>>
Short == Len(s) < 3
(* Where TLC stops with an error, the import stops too.                       *)
RemoveFar == RemoveAt(s, Len(s) + 2) = s
RemoveBelow == RemoveAt(s, -1) = s
MaxEmpty == Max({}) = 0
MinEmpty == Min({}) = 0
CommonEmpty == LongestCommonPrefix({t \in {s} : FALSE}) = <<>>
================================================================================
