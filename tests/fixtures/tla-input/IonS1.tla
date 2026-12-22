---- MODULE IonS1 ----
\* Fixture (intern.rs replay): when does TLC 1.7.4 first meet a name
\* of the ROOT module text? Each pair is written so that the hypotheses give
\* different orders. Written predictions (H-parse: SANY interns every token
\* image, identifiers, field names and string literals alike, in the order of
\* the text, when it parses the module; comments are not tokens):
\*   Q7 (built-in names): <<"q7k", ...the names SANY knows at start..., "q7z", ...>>
\*      H-parse: "q7k" (cfg) first; STRING and TRUE before "q7z" (the native
\*      table intern_order.rs lists them before the root text); the other words
\*      after "q7z", in the order they are first written below.
\*   Q1 <<"q1s2", "q1s1">>          (first written order; not alphabetical)
\*   Q2 <<"q2zid", "q2yid">>        (an identifier interns the same name)
\*   Q3 <<"q3zfl", "q3yfl">>        (a record field name interns the name)
\*   Q4 <<"q4yc", "q4zc">>          (a comment does not intern)
\*   Q5 <<"q5zu", "q5yu">>          (Q5a is never evaluated; it still interns)
\*   Q7 in full (H-parse, no name known at start): "q7k", then the root tokens
\*      before Q7z ("MODULE", "EXTENDS", "TLC", "Sequences", "CONSTANT", "=="),
\*      "q7z", "FALSE", "RECURSIVE", "IF", "THEN", "ELSE", "LET", "CHOOSE", "TRUE",
\*      "IN", "ASSUME", then the rest in the order of the literal set.
\*   Q6 <<"6060", "q6y">>           (a number token interns its image)
\*   Q8 <<"q8zb", "q8y">>           (a bound variable name interns)
\*   Q9 <<"q9zd", "q9y">>           (a field name after a dot interns)
EXTENDS TLC, Sequences
CONSTANT K
Q7z == "q7z"
\* q4zc in a comment, and "q4zc" as a string in a comment
(* q4zc "q4zc" *)
Q1a == "q1s2"
Q1b == "q1s1"
q2zid == 1
Q2b == "q2yid"
Q3a == [q3zfl |-> 1]
Q3b == "q3yfl"
Q4b == "q4yc"
Q5a == "q5zu"
Q5b == "q5yu"
Q6a == 6060
Q6b == "q6y"
Q8a == \A q8zb \in {} : FALSE
Q8b == "q8y"
Q9a(r) == r.q9zd
Q9b == "q9y"
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
ASSUME PrintT(<<"Q7", Ord({K, Q7z, "UNION", "SUBSET", "STRING", "OTHER", "ENABLED", "DOMAIN", "CASE", "BOOLEAN", "UNCHANGED", "EXCEPT", "TRUE", "FALSE", "IF", "THEN", "ELSE", "LET", "IN", "CHOOSE", "RECURSIVE", "ASSUME", "Nat", "Seq", "Len", "TLC", "Sequences", "CONSTANT", "MODULE", "EXTENDS", "=="})>>)
ASSUME PrintT(<<"Q1", Ord({Q1a, Q1b})>>)
ASSUME PrintT(<<"Q2", Ord({"q2zid", Q2b})>>)
ASSUME PrintT(<<"Q3", Ord({"q3zfl", Q3b})>>)
ASSUME PrintT(<<"Q4", Ord({"q4zc", Q4b})>>)
ASSUME PrintT(<<"Q5", Ord({Q5b, "q5zu"})>>)
ASSUME PrintT(<<"Q6", Ord({"6060", Q6b})>>)
ASSUME PrintT(<<"Q8", Ord({"q8zb", Q8b})>>)
ASSUME PrintT(<<"Q9", Ord({"q9zd", Q9b})>>)
====
