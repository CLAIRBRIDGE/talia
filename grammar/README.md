# Reading Talia's grammar

The compiler reads [talia.pest](talia.pest) through Pest. The
[grammar reference](../docs/reference/grammar.md) is the user-facing statement of
that grammar, kept in step with it by `tests/it/parser/grammar.rs`. Read
[the Rust frontend guide](../src/parser/README.md) for its AST builders.
Future syntax changes start in the executable Pest grammar. [semantics.md](semantics.md)
states the main checking rules and points to their implementation. The layout
notes below describe the implemented language.

## Layout and lexical rules

- Spaces, tabs, and carriage returns are ignored outside strings. LF remains a
  token. A `#` comment ends before LF, so it does not remove the line separator.
- Declarations, action statements, block updates, enum constructors, scenario
  inputs, and case arms require newlines between entries. The final entry may
  touch the closing brace. Semicolons are not separators.
- Comma-delimited parameter, type-argument, call-argument and spec-clause target
  lists allow newlines and a trailing comma. Writes in `next` blocks use `=`.
- Expressions may start after newlines and continue with an infix operator on
  the following line. A postfix call, index, or field access must attach on the
  same line as the preceding expression. Parenthesized expressions allow
  newlines before `)`; index expressions currently do not skip a newline before
  `]`. These details are not a proposal for a new layout policy.
- An expression block contains zero or more `let` bindings followed by one final
  expression. An action block instead contains guards, named assertions, local
  bindings and an action selection. The checker validates that there is one
  terminal selection. `derived` is recognized in these block positions only so
  the parser can give the directed `derived declarations are top level` error.
- Spec clauses occupy one line each. Empty `run` and `expect ... for` target
  lists are invalid.
- Identifiers use ASCII letters, digits, and `_`, with a nondigit first character.
  Integer tokens contain digits only; negative values use unary `-`.
- Strings support `\n`, `\r`, `\t`, `\"`, and `\\`. A physical newline ends the
  string with `string not closed on this line`. Unsupported escapes produce a diagnostic.
  The current backend additionally rejects characters above U+00FF and controls
  other than newline/carriage return/tab. This restriction is checked after
  parsing; UTF-8 comments and source filenames are separate from modeled strings.

Tokens and precedence levels are defined in [talia.pest](talia.pest).
[expressions.rs](../src/parser/expressions.rs) folds the recognized levels into AST nodes.

## Binding strengths

Use `=>` for implication and `<=>` for Boolean equivalence. The word `implies`
is an ordinary identifier. Case branches and return types use `->`.

From weakest to strongest:

| Level | Operators | Association |
| --- | --- | --- |
| 1 | `<=>` | Left |
| 2 | `=>` | Not chainable |
| 3 | `||` | Left |
| 4 | `&&` | Left |
| 5 | `==`, `!=`, `<`, `>`, `<=`, `>=`, `in`, `notin`, `subseteq` | Not chainable |
| 6 | `??` | Right |
| 7 | `..` | Left |
| 8 | `+`, `-`, `union` | Left |
| 9 | `*`, `//`, `%`, `intersect` | Left |
| 10 | Prefix `!`, `-`, `pick`, contextual `enabled` | Prefix nesting |
| 11 | `^` | Right |
| Strongest | Calls, indexing, field access | Postfix chaining |

`//` rounds down (`-7 // 2 == -4`) and has the same precedence as `*` and `%`.
Parentheses make grouping explicit. Implications and comparisons cannot be
chained. Power binds more tightly than prefix `-`, so `-2 ^ 2` means
`-(2 ^ 2)`.

## Parser decisions that plain EBNF does not explain

The implementation uses lookahead at these boundaries:

1. `all id in domain { predicate }` and `any ...` select the binder form when a
   binder list and body block follow the keyword. The callback form
   `all(domain, fn(id) { predicate })` is an ordinary call. Without binders or
   callback parentheses, `all value` and `any value` consume a Boolean set or
   list.
2. After a case arm's `->`, an opening brace always selects an expression block.
   A set result therefore uses a block containing a set: `True -> { {1, 2} }`.
3. After quantifier binders, or after `|` or `|->` in a comprehension, an
   opening brace selects an expression block.
4. Keyword-led primary forms take priority over the fallback reference word.
   Binding positions reject reserved keywords. `state`, `init`, and `step` are
   also rejected as values. See the
   [permissiveness audit](../docs/reference/grammar.md#permissiveness-audit).
5. `enabled` is contextual only when followed on the same line by an action-like
   operand. `assert name { condition }` is an action statement; its condition is
   an ordinary expression block and may itself contain `enabled`.

The parser also recognizes `init(...)`, empty enum syntax, and empty case syntax.
The grammar records recognition; semantic checks reject invalid/unsupported uses.
Use `init { ... }` to initialize state. The parser rejects `|>`.

## Keeping the grammar and code aligned

When adding syntax, update the Pest grammar/builders and readable Rust parser fixtures together. Keep this explanatory material consistent with the executable grammar. When changing what
a parsed construct means, update the semantic rule and conformance cases instead.
Do not silently fix the compatibility details above as part of a refactor.

The parser fixtures check layout, trailing commas, comments, keyword bindings,
precedence/association, quantifier forms, and unsupported separators. The existing
TLC expression-precedence and call/block equivalence cases verify behavior after
parsing. Pest generates the recognizer; semantic checking remains ordinary Rust code.
