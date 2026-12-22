---- MODULE CenScopeRoot ----
\* Census (C <-[M] Def with M the root module): a scoped substitution of the root module.
EXTENDS Naturals
VARIABLE x
Cap == 1
Wide == 2
Init == x = 0
Next == x' = (x + 1) % (Cap + 1)
Inv == x <= Cap
====
