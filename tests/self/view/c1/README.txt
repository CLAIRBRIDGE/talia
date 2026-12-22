Option C1 of the view rule, written by hand (talia does not generate these).

Each file takes two states a and b that satisfy the declared types (and, where said, an
invariant) and have the same view value, and asserts that the one-step condition of
Part B FAILS for them: a state observation differs, an action is enabled in one and
not in the other, or one action leads to two different view values or step
observations. Every action of these models is deterministic, so "the same action from
the other state" is a function and no quantifier is needed.

unsat: no such pair among type-correct states, so the view is safe (strict).
sat:   a pair (the model) for which the condition fails. It is a refusal; the pair may
       not be reachable, so a sat is "cannot prove safe", not "unsafe".

Run: z3 FILE.smt2
