---- MODULE PB5B ----
\* Probe PB5B: PB5A again with markers: "PB5B" (first root token), "Seq" (Sequences), "zz" (a string only).
\* Written prediction: "PB5B" right after "@" (so the start list is "'" .. "@");
\* every later name is met in a standard module or is a string; "zz" last.
EXTENDS Integers, TLC
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"zz", "Seq", "PB5B", "'", "!", "#", "##", "$", "$$", "%", "%%", "&", "&&", "(+)", "(-)", "(.)", "(/)", "(\\X)", "*", "**", "+", "++", "-", "-+->", "--", "-|", "-.", "..", "...", "/", "//", "/=", "/\\", "::=", ":=", ":", "<", "<:", "<=>", "=", "=<", "=>", "=|", ">", ">=", "??", "@@", "@", "\\", "\\/", "^", "^^", "^+", "^*", "^#", "|", "|-", "|=", "||", "~>", "~", "[]", "<>", "\\approx", "\\asymp", "\\bigcirc", "\\bullet", "\\cap", "\\cdot", "\\circ", "\\cong", "\\cup", "\\div", "\\doteq", "\\equiv", "\\geq", "\\gg", "\\in", "\\intersect", "\\union", "\\land", "\\leq", "\\ll", "\\lor", "\\lnot", "\\neg", "\\o", "\\odot", "\\ominus", "\\oplus", "\\oslash", "\\otimes", "\\prec", "\\preceq", "\\propto", "\\sim", "\\simeq", "\\sqcap", "\\sqcup", "\\sqsubset", "\\sqsupset", "\\sqsubseteq", "\\sqsupseteq", "\\star", "\\subset", "\\subseteq", "\\succ", "\\succeq", "\\supset", "\\supseteq", "\\uplus", "\\wr", "\\notin", "\\times", "\\X", "\\E", "\\A", "\\EE", "\\AA", ":>", "|->", "->", "<-", "<<", ">>", "ENABLED", "UNCHANGED", "SUBSET", "UNION", "DOMAIN", "STRING", "FALSE", "TRUE", "BOOLEAN", "Nat", "Int"})
====
