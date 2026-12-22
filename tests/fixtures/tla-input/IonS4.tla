---- MODULE IonS4 ----
\* Fixture (intern.rs replay), after IonS3: does TLC 1.7.4 know any of
\* these words before it parses the root module (names of its own Java tables,
\* such as the TLCGet names, and common words of specs)? The cfg value "lead" is
\* met first; "IonS4" is the first token of the root; L2 is the root's first
\* string. A word printed before "IonS4" is known before the root parse; between
\* "IonS4" and "lead2" it is an identifier of some module; after "lead2" it is
\* met only at its place in the literal below.
\* Written prediction: no word before "IonS4" except the 9 names of IonS3 (none of
\* them is in this list); a, b, n, x, s, e, i, j, m, p, t, v, S, T, F, d, f, g,
\* w, seq, val, out, Op, Test (identifiers of Naturals, TLC, Sequences,
\* FiniteSets) between "IonS4" and "lead2"; every other word after "lead2" in the
\* order of the literal.
EXTENDS TLC, Sequences, FiniteSets, Integers
CONSTANT K
L2 == "lead2"
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
ASSUME PrintT(<<"W", Ord({K, L2, "IonS4", "EXTENDS",
  "foo", "level", "diameter", "distinct", "duration", "queue", "generated", "config",
  "spec", "action", "stats", "mode", "bfs", "depth", "seed", "fingerprint", "worker",
  "exit", "pause", "Token", "UnnamedAction", "init", "Init", "Next", "next", "name",
  "value", "result", "error", "state", "states", "trace", "behavior", "done", "start",
  "idle", "ready", "left", "right", "up", "down", "a", "b", "c", "x", "y", "z", "n",
  "msg", "type", "val", "tok", "black", "white", "red", "green", "phase", "id", "r",
  "q", "k", "s", "e", "i", "j", "m", "p", "t", "v", "S", "T", "F", "d", "f", "g", "w",
  "seq", "out", "Op", "Test", "N", "M", "P", "R", "self", "pc", "Done", "stack",
  "procedure", "vars", "Spec", "Termination", "TypeOK", "Inv", "Nodes", "Node",
  "Proc", "Procs", "Values", "Value", "None", "Nil", "null", "nil", "true", "false"})>>)
====
