# Reading the Pest frontend

Start with [grammar/talia.pest](../../grammar/talia.pest). It describes syntax;
Pest generates the recognizer during Cargo compilation. You do not edit generated
parser code. [parser.rs](../parser.rs) matches a complete source file and sends the
recognized declarations to the builders here.

| File | Role |
| --- | --- |
| [declarations.rs](declarations.rs) | Build declarations, parameters, annotations, expectations and expression blocks |
| [expressions.rs](expressions.rs) | Build expression nodes, fold precedence levels, and attach calls/indexing/member access |
| [actions.rs](actions.rs) | Build guards, local bindings, choices and simultaneous update lists |
| [process.rs](process.rs) | Read a `process` declaration and the stage headers of its members, and lower them to the hand-written form |
| [source.rs](source.rs) | Convert Pest byte positions into UTF-16 source offsets and line/column locations |

The returned AST is defined in [ast.rs](../ast.rs). Type checking and modeling
restrictions remain in [check.rs](../check.rs); TLA+ emission remains in
[emit.rs](../emit.rs). A successful parse does not establish that the model is
well typed or supported by the backend.

For a Rust learner, the recurring pieces are:

- `Pair<Rule>` is one matched grammar rule with its source text and children.
- `into_inner()` iterates those children. `Rule::...` identifies the production.
- `Result<T>` returns either a built value or a source-located diagnostic.
- `&Source` borrows the read-only source-location helper for this parse.
- `Box<Expr>` stores a recursive expression child. The returned AST owns its
  strings and children, so it does not borrow the input after parsing ends.
- `expect(...)`/`unwrap()` in builders rely on shapes guaranteed by the grammar.
  Grammar changes must update those builders and tests together. Rust does not
  statically prove the number of children in a Pest pair.

The expression levels use repetition and a left fold rather than left recursion.
The grammar restricts implication and comparison to one operator per level.
`Parsed.end` retains a closing parenthesis position even when parentheses do not
become AST nodes; that keeps enclosing spans covering the authored expression.

To change syntax, update the grammar and relevant builder, then run Rust tests,
the CLI corpus, and the relevant TLC conformance cases. The [testing guide](../../tests/README.md)
contains commands.
