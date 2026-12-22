---- MODULE PB6S ----
\* Probe PB6S: the full start table. Candidates: the 120 names of
\* PB5B, every quoted symbol, backslash word and $ name found in the class files
\* of tla2sany (jar 1.7.4), plus "<=", \exists, \forall, \always. Markers: "PB6S"
\* (the first root token), "zz" (a string only, written first).
\* Written prediction: every symbol of SANY's operator table, "<=" included, and
\* every $ built-in name rank before "PB6S"; candidates that are not TLA+ tokens
\* (\b, \n, ---> ...) rank as strings after "zz", in text order.
EXTENDS Integers, TLC
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"zz", "PB6S", "'", "^", "/", "*", "-", "-.", "+", "=", "\\lnot", "~", "\\neg", "\\land", "/\\", "\\lor", "\\/", "~>", "=>", "[]", "<>", "ENABLED", "UNCHANGED", "SUBSET", "UNION", "DOMAIN", "^+", "^*", "^#", "\\cdot", "\\equiv", "<=>", "-+->", "/=", "#", "\\subseteq", "\\in", "\\notin", "<", "\\leq", "=<", ">", "\\geq", ">=", "\\times", "\\X", "\\", "\\intersect", "\\cap", "\\union", "\\cup", "...", "..", "|", "||", "&&", "&", "$$", "$", "??", "%%", "%", "##", "++", "--", "**", "//", "^^", "@@", "|-", "|=", "-|", "=|", "<:", ":>", ":=", "::=", "\\oplus", "(+)", "\\ominus", "(-)", "\\odot", "(.)", "\\oslash", "(/)", "\\otimes", "(\\X)", "\\uplus", "\\sqcap", "\\sqcup", "\\div", "\\wr", "\\star", "\\o", "\\circ", "\\bigcirc", "\\bullet", "\\prec", "\\succ", "\\preceq", "\\succeq", "\\sim", "\\simeq", "\\ll", "\\gg", "\\asymp", "\\subset", "\\supset", "\\supseteq", "\\approx", "\\cong", "\\sqsubset", "\\sqsubseteq", "\\sqsupset", "\\sqsupseteq", "\\doteq", "\\propto", "STRING", "FALSE", "TRUE", "BOOLEAN", "@", "!!", "!", "(", "(*", ")", "*)", ",", "--->", "->", "-|-", ".", ":", "::", "<-", "<<", "<=", "==", ">>", ">>_", "[", "]", "]_", "_", "{", "{|", "|->", "|}", "}", "\\A", "\\AA", "\\B", "\\E", "\\EE", "\\O", "\\OY", "\\P", "\\S", "\\SY", "\\W", "\\Y", "\\always", "\\b", "\\exists", "\\f", "\\n", "\\r", "\\t", "\\u", "$BoundedChoose", "$BoundedExists", "$BoundedForall", "$CartesianProd", "$Case", "$Except", "$FcnConstructor", "$Have", "$IfThenElse", "$NonRecursiveFcnSpec", "$Nop", "$OY", "$Other", "$Pair", "$Pfcase", "$Pick", "$Qed", "$RcdConstructor", "$RcdSelect", "$RecursiveFcnSpec", "$SF", "$SY", "$Seq", "$SetEnumerate", "$SetOfFcns", "$SetOfRcds", "$SquareAct", "$Subexpression", "$Take", "$TemporalExists", "$TemporalForall", "$TemporalWhile", "$Tuple", "$UnboundedChoose", "$UnboundedExists", "$UnboundedForall", "$WF", "$Witness", "\\forall"})
====
