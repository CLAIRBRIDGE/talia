---- MODULE MvoScopedM ----
\* The module of the scoped cfg value None = [MvoScopedM]v (fixtures MvoScoped
\* and MvoScopedQuant): None is a definition of the module, as in ScopedValM.
CONSTANT S
None == CHOOSE v : v \notin S
====
