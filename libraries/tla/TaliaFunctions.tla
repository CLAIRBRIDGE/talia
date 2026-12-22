--------------------------- MODULE TaliaFunctions ---------------------------
\* Standalone support for Talia's map.sum_on. This implements the map fold
\* interface; no community-module installation is required.
FoldFunctionOnSet(op(_, _), base, f, keys) ==
    LET fold[S \in SUBSET keys] ==
            IF S = {} THEN base
            ELSE LET key == CHOOSE k \in S : TRUE
                 IN op(f[key], fold[S \ {key}])
    IN fold[keys]
=============================================================================
