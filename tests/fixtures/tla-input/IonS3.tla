---- MODULE IonS3 ----
\* Fixture (intern.rs replay), after run 1. Questions:
\*  (1) the full list of names SANY knows at start (run 1 found ENABLED,
\*      UNCHANGED, SUBSET, UNION, DOMAIN, STRING, FALSE, TRUE, BOOLEAN among 30);
\*  (2) whether the cfg interns the names of its keyword lines (INIT, NEXT,
\*      INVARIANT targets) or the constant name K, after its values;
\*  (3) whether the module name in the header and a few operator images intern;
\*  (4) the parse order when an INSTANCEd module EXTENDS another module.
\* Run 2 (03:20): semantic error (no \o): Sequences added to EXTENDS; predictions unchanged
\* except that Sequences joins the parse order after TLC.
\* Written predictions:
\*  "A": <<"lead", [the names SANY knows at start, the 9 of run 1 and maybe
\*       more keywords], "IonS3"?, "EXTENDS", ..., the root's keywords and
\*       identifiers in text order ("Zinit", "Znext", "Zinv", "K" at their place
\*       in the root text: earlier probes found cfg keyword targets not met before the
\*       values, and I predict they are met only at the root parse), ...,
\*       "lead2", the unused keywords in the order of the literal>>
\*  Parse order (4), H-ext-first (extendees of all known modules, then
\*  instancees, then again): IonS3, IonS3A, TLC, IonS3I, IonS3E, Naturals, Sequences,
\*  FiniteSets, IonS3X; or IonS3X right after IonS3I. Both are recorded, no pick.
EXTENDS IonS3A, TLC, Sequences
CONSTANT K
VARIABLE x3
L2 == "lead2"
I == INSTANCE IonS3I
Zinit == x3 = 0
Znext == x3' = x3
Zinv == x3 \in {0} /\ (x3 = 0 \/ x3 # 1)
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
ASSUME PrintT(<<"A", Ord({K, L2, "IonS3", "K", "Zinit", "Znext", "Zinv", "x3", "6060",
  "ACTION", "ASSUME", "ASSUMPTION", "AXIOM", "BOOLEAN", "BY", "CASE", "CHOOSE",
  "CONSTANT", "CONSTANTS", "COROLLARY", "DEF", "DEFINE", "DEFS", "DOMAIN", "ELSE",
  "ENABLED", "EXCEPT", "EXTENDS", "FALSE", "HAVE", "HIDE", "IF", "IN", "INSTANCE",
  "LAMBDA", "LEMMA", "LET", "LOCAL", "MODULE", "NEW", "OBVIOUS", "OMITTED", "ONLY",
  "OTHER", "PICK", "PROOF", "PROPOSITION", "PROVE", "QED", "RECURSIVE", "SF_",
  "STATE", "STRING", "SUBSET", "SUFFICES", "TAKE", "TEMPORAL", "THEN", "THEOREM",
  "TRUE", "UNCHANGED", "UNION", "USE", "VARIABLE", "VARIABLES", "WF_", "WITH",
  "WITNESS", "Nat", "Int", "Real", "Infinity", "INIT", "NEXT", "INVARIANT",
  "\\in", "=", "#", "/\\", "\\/", "'", "\\cup", "..", "|->", "==", "<<", ">>", "-", "+"})>>)
====
