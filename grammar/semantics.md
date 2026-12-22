# Semantic rules and their implementation

The grammar answers “can this be parsed?” These rules answer “is this parsed model
well formed?”

The native checker is [src/check.rs](../src/check.rs). `check` creates the checked
model and invokes `Checker::run`, then the structural expression normalizer; the returned model feeds
[src/emit.rs](../src/emit.rs). The checker is still a large module: the earlier
TypeScript phase split has been retired, and a comparable Rust decomposition is
remaining maintainability work.

## Reading the native checker

| Function or type | Responsibility |
| --- | --- |
| `Type`, `Types` | Inference variables, unification, occurs check and complete-type checks |
| `Checker::run` | Collect names and signatures, constrain declarations/bodies, require complete model types, check scenarios/expectations/cases, order definitions |
| `annotation`, `arguments`, `bind` | Interpret annotations and create local scopes |
| `expr`, `block`, `builtin` | Infer expression/block types and instantiate builtin signatures |
| `body`, `selection`, `updates` | Validate action paths, alternatives and simultaneous update targets |
| `validate_spec` in `src/check/spec.rs` | Recognize the supported initialization/adjacent-step/stuttering formula, shared by backends |
| `expectations` | Validate outcome kinds and referenced specs/scenarios |
| `order_and_levels`, `references` | Reject recursion and propagate dependencies/current-state reads |
| `normalize` in `src/check/normalize.rs` | Propagate expression levels, check temporal data boundaries, expand temporal helper calls and lower Boolean equality |

Order matters. A scenario must not invent an unused parameter's type. Case
coverage waits until inference has resolved its input type. Unification shares
inference variables across uses of a declaration; builtins instantiate fresh
variables per call.

## Names, scopes, and annotations

Global declarations must be unique and cannot replace builtin roots. Enum
constructors must be unambiguous and cannot collide with declarations. Local
bindings are checked in their own scope, with `_` deliberately unbound. Entering a
helper, lambda, binder, or block creates a local scope; duplicate local bindings
are rejected according to the existing scope rules.

Local bindings take precedence over builtin-call recognition. For example, a
parameter named `min` is resolved as that parameter, not silently as the builtin.
Name inference distinguishes value declarations from actions and branches: an
action is called through action selection, not a pure expression.

Supported annotations are `Int`, `Bool`, `String`, named enums, `Set(T)`, and
`Map(K, V)`. A fixed-domain state's annotation describes its element type. Pure
helpers are monomorphic: all uses constrain the same signature. Builtins get
fresh collection/key/value variables for each call.

Implementation: `Checker::bind`, `arguments`, `annotation`, and `run` in
[src/check.rs](../src/check.rs). `Types::unify` performs unification with an occurs check.

## Expression rules

Here `K`, `V`, and `T` mean inference variables, not additional source syntax.
“Require” means unify with the stated type and report a source-located conflict.

| Construct | Required inputs | Result |
| --- | --- | --- |
| Integer / Boolean / string literal | — | `Int` / `Bool` / `String` |
| `!value` | `value: Bool` | `Bool` |
| `-value` | `value: Int` | `Int` |
| `left + right`, `-`, `*`, `%` | Both `Int` | `Int` |
| `<`, `>`, `<=`, `>=` | Both `Int` | `Bool` |
| `&&`, `||`, `=>`, `<=>` | Both `Bool` | `Bool` |
| `==`, `!=` | Both unify with the same type | `Bool` |
| `low..high` | Both `Int` | `Set(Int)` |
| `mapping[key]` | `mapping: Map(K,V)`, `key: K` | `V` |
| `{ id in domain \| value }` | `domain: Set(K)`; infer body with `id: K` | `Map(K,V)` |
| `all`/`any` binder form | `domain: Set(K)`; body `Bool` under `id: K` | `Bool` |
| Lambda | Bind parameter types; infer the body; check optional annotations | Function type |
| Helper call | Arguments unify with the helper's parameter types | Helper result type |
| `case` | Patterns agree with the input type; every arm result unifies | Unified arm result |
| `always` / `eventually` | Boolean body in a temporal context | `Bool` |

For addition, the rule is directly visible in expression inference:

```text
infer the left expression
infer the right expression
require both to have type Int
return Int
```

`Checker::block` handles local `let` bindings before the final expression. Case
inference records a coverage obligation; `Checker::run` checks it after
type inference is complete. This is a small example of attributes flowing down
(scope and permitted temporal context) and up (inferred type and obligations).

This table is a typing summary, not the complete acceptance policy. For example,
function-valued equality may unify in the checker but is rejected by the emitter,
which supports function values only in specific callback positions. Full
first-class functions are not implemented.

## Expression levels and the logical core

After ordinary type inference and dependency checking, `src/check/normalize.rs`
computes constant, current-state and temporal levels through expressions. Source
type facts select the Boolean equality rule from the operand type, not the
equality's always-Boolean result type.

```text
Bool equality(P, Q)       -> (P && Q) || (!P && !Q)
Bool inequality(P, Q)     -> !((P && Q) || (!P && !Q))
Boolean equivalence(P,Q)  -> (P && Q) || (!P && !Q)
non-Bool equality(P,Q)    -> ordinary data equality
```

Logical connectives propagate the maximum operand level. `always`/`eventually`
produce a temporal formula. Ordinary data operations, map values/keys/domains,
case input/results, action calculations and state updates require at most
current-state values. A quantifier with a temporal body requires a constant domain
in this backend; ordinary state-predicate quantifiers may use a state-dependent
domain. These restrictions produce source diagnostics rather than disabled paths.

Helper requirements are checked by structurally substituting checked arguments
into the body and propagating the resulting levels. Unused arguments do not invent
result dependencies. Calls with temporal arguments are emitted expanded because
the pinned TLC cannot process the tested parameterized temporal calls. Ordinary
helper calls are preserved. Local definitions are substituted, and bound variables
receive names unavailable in authored source to prevent capture of globals or
caller expressions. Callback forms normalize to their equivalent finite
quantifier/map forms.

No source level annotations are required. Named helper definitions retain the
existing pure-expression context rule; this does not introduce temporal operators
inside every `fn` declaration, higher-order parameters or temporal map data.
General action/trace expressions keep their dedicated validation boundaries.

The Boolean law has an abstract Lean proof, and actual emitted fixtures are
checked with SANY/TLC. The level/substitution pass itself is not formally certified.

## Builtin signatures

`Checker::builtin` in [src/check.rs](../src/check.rs) contains arity and type
rules. Arity is checked before arguments are inferred so a wrong-arity call
retains its diagnostic priority.

| Builtin | Inputs | Output |
| --- | --- | --- |
| `all`, `any` | `Set(K)`, function `K → Bool` | `Bool` |
| `min`, `max`, `int.mod` | `Int`, `Int` | `Int` |
| `set.range` | `Int`, `Int` | `Set(Int)` |
| `map.from_keys` | `Set(K)`, function `K → V` | `Map(K,V)` |
| `map.insert` | `Map(K,V)`, `K`, `V` | Original map type |
| `map.keys` | `Map(K,V)` | `Set(K)` |
| `set.empty` | No arguments | `Set(K)`, constrained by its uses |
| `set.of` | Zero or more values of one unified type `K` | `Set(K)` |
| `set.insert` | `Set(K)`, `K` | Original set type |
| `set.contains` | `Set(K)`, `K` | `Bool` |
| `set.is_empty` | `Set(K)` | `Bool` |

Positive-divisor modulo checks and missing-key checks are runtime obligations in
the emitted TLA+, not extra Boolean guards that remove invalid behavior.

## Actions and updates

An action body may have `require`, `assert` and `let` statements followed by one
terminal selection: `next`, an action/branch invocation, an inline action, or a
`choose`. Nothing may follow that terminal selection on the same path. Empty
bodies are invalid; `next {}` is an explicit complete-state self-loop.

`require` contributes to the action guard. `assert name { condition }` does not:
it observes the guarded path and creates a separate assertion-property failure
edge when its Boolean condition is false. Consequently `enabled action_name`
uses only the real guard and ignores assertions. Assertion conditions are still
ordinary state-level expressions, may contain `enabled other_action`, and take
part in enabled self-reference and cycle checks. `derived` declarations are
top-level state expressions; the grammar recognizes block-local `derived` only
to produce the directed `use let` diagnostic.

Unbound `choose` checks each alternative as a selection. A guarded alternative
therefore needs an `action { ... }` scope. Bound `choose id in domain` introduces
an element of the domain's set type and checks the body as an action path.

For an update:

1. Resolve the root target and require a state declaration.
2. For initialization, require a complete value rather than an indexed write.
3. Reject repeated targets and whole-map/index overlap. Structurally identical
   keys are detected statically; dynamically coincident keys remain runtime checks.
4. Infer values and keys in the incoming scope. Unify them with the state type.
5. Permit `|->` only for a fixed-domain state in initialization.
6. For initialization, require a value for every declared state variable.

Omitted-next preservation and simultaneous evaluation are implemented by the
emitter and checked independently by TLC and the Lean pilot. The checker does not
simulate updates by changing the scope after each assignment.

## Scenarios, expectations, and remaining boundaries

Spec symmetry is validated per selected scenario. Every named set is a disjoint
`const` or `param` set of fieldless constructors from one enum. The checker
evaluates constants, verifies invariance under a transposition and a full-cycle
generator for each set, rejects `pick` over types containing the symmetric enum,
and rejects groups above 5,040 permutations. Native safety exploration keys its
visited set by canonical orbit representatives; temporal exploration is
unreduced.

Scenario inputs must target declared parameters, appear once, include every
required parameter, and match already inferred model types. Expectations attach
only to properties, use outcomes compatible with the property kind, and refer to
known spec/scenario names without duplicate targets.

The backend still validates the exact supported trace-spec shape, literal scenario
values, supported callback usage, and unsupported target expressions. Those checks
remain in `src/emit.rs`. A future phase split can move them, but must
preserve diagnostic behavior deliberately; a successful checker result does not mean every
backend restriction has been validated before emission.

Definition ordering rejects mutual recursion. Direct self-recursion is checked
for structural descent or a `decreases` measure and is unrolled to a
model-derived bound on Apalache and native Z3. It also propagates current-state
reads through helper dependencies and rejects them in constants, assumptions,
fixed-domain declarations, scenarios, and initialization in the current slice.

## Verification

Rust tests cover inference, action shapes, scenarios, expectations and diagnostics.
The CLI corpus records explicit acceptance and diagnostic obligations for the
bundles in [tests/compiler/cases.json](../tests/compiler/cases.json). TLC checks
independent reference graphs and deliberate faults; Lean checks the abstract
update rule and observed finite Boolean relations. See [the testing guide](../tests/README.md).

The historical migration compared Rust/Pest and TypeScript acceptance, TLA+/config
bytes and manifest values before removing TypeScript. That is bounded comparison
evidence, not an obligation to keep a second implementation or a proof of the
native compiler for arbitrary input.
