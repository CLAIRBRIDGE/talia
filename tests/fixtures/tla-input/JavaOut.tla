---------------------------- MODULE JavaOut ----------------------------
\* SVG and IOUtils: a definition that uses one of their
\* operators and that nothing checked reaches is left out with a note.
EXTENDS Naturals, SVG, IOUtils, Randomization
VARIABLE n
Init == n = 0
Next == n' = (n + 1) % 3
Inv == n < 3
Picture == Circle(n, 2, 3, <<>>)
Frame == Group(<<Picture>>, <<>>)
Dump == IOExec(<<"ls">>).exitValue = 0
Drawn == Frame.name = "g"
Rnd == RandomSubset(1, {1, 2})
========================================================================
