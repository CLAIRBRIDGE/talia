---- MODULE IonS2 ----
\* Fixture (intern.rs replay): in which order does TLC 1.7.4 read the
\* modules of a spec? Each module writes its own string; no module that is read
\* earlier writes it. Module graph: IonS2 EXTENDS IonS2A, IonS2B, Sequences, IonS2L and
\* writes I == INSTANCE IonS2I; IonS2A EXTENDS IonS2C and has LOCAL INSTANCE IonS2E;
\* IonS2B EXTENDS IonS2D. IonS2L writes "Len" (a name of Sequences) and "nl".
\* Written predictions:
\*   H-BFS (root text first; then a work list: each module's EXTENDS names,
\*   then its INSTANCE names, modules in the order they were found; this is
\*   what the native table intern_order.rs shows for TLC, Integers, Sequences):
\*     <<"S", <<"nr", "zst", "na", "nb", "Len", "nl", "ni", "nc", "ne", "nd">>>>
\*   H-DFS (each module's dependencies right after it):
\*     <<"S", <<"nr", "zst", "na", "nc", "ne", "nb", "nd", "Len", "nl", "ni">>>>
\*   H-sem (strings interned in the semantic pass, dependencies first):
\*     "nc" and "ne" before "na", "nd" before "nb", "nr" late.
\* RUN 1 (03:17) showed a semantic error (no TLC for PrintT): TLC added LAST.
\* Run 1 also showed the parse order IonS2, IonS2A, IonS2B, Sequences, IonS2L, IonS2C,
\* IonS2D, IonS2I, IonS2E, Naturals and the semantic order IonS2C, IonS2E, IonS2A, IonS2D,
\* IonS2B, Naturals, Sequences, IonS2L, IonS2I, IonS2, and IonS1 Q7 showed strings after
\* every identifier. NEW prediction (H-sem2: identifiers at parse, strings in
\* the semantic order, each module in text order; "Len" is an identifier of
\* Sequences.tla, so it is met at parse):
\*     <<"S", <<"Len", "nc", "ne", "na", "nd", "nb", "nl", "ni", "nr", "zst">>>>
\*   Identifiers (Q2 of IonS1 across modules): IonS2C defines nidc, IonS2 defines
\*   nidr; the strings are written only in IonS2E (read after both):
\*     <<"N", <<"nidr", "nidc">>>>
EXTENDS IonS2A, IonS2B, Sequences, IonS2L, TLC
SR == "nr"
Szst == "zst"
nidr == 1
I == INSTANCE IonS2I
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
ASSUME PrintT(<<"S", Ord({SR, Szst, SA, SB, SC, SD, SEA, SLen, SLate, I!SI})>>)
ASSUME PrintT(<<"N", Ord(SNids)>>)
====
