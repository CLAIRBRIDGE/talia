# Grammar reference

The compiler, formatter's parser check, language server and live view all parse Talia with the
Pest grammar in [grammar/talia.pest](../../grammar/talia.pest). This reference reproduces its
rules in source order alongside the precedence rules, reserved words and library signatures that
form the [syntax of Talia 0.7](compatibility.md).

Use the [permissiveness audit](#permissiveness-audit) to check whether the parser accepts a
borderline form. The [language reference](language.md) explains what each construct means.

## Notation

Each rule is written `name ::= body ;`, one rule per line, in the order of the
Pest file. The bodies are the Pest expressions with Pest's `~` sequencing written
as a space:

| Notation | Meaning |
| --- | --- |
| `"text"` | Literal text. Pest escapes apply inside quotes (`"\n"`, `"\""`, `"\\"`). |
| `a b` | `a` followed by `b`. Outside atomic rules, `WHITESPACE` and `COMMENT` may appear between them. |
| `a \| b` | Ordered choice: `b` is tried only when `a` fails. |
| `a?`, `a*`, `a+` | Optional, zero or more, one or more. |
| `!a`, `&a` | Negative and positive lookahead. They consume nothing. |
| `SOI`, `EOI`, `ANY` | Start of input, end of input, any one character. |
| `ASCII_ALPHA`, `ASCII_DIGIT`, `ASCII_ALPHANUMERIC` | ASCII character classes. |
| `(* silent *)` | The rule matches but produces no parse-tree node of its own. |
| `(* atomic *)` | No implicit whitespace or comments inside the rule. |

The order of a choice matters, because the grammar is a parsing expression grammar,
not a context-free grammar. An earlier alternative wins, so `a | b` never backtracks
into `b` once `a` matches. The lookaheads state the boundaries in
[Layout and line breaks](#layout-and-line-breaks).

Three rule names recur in the bodies:

- The silent `lines` rule matches zero or more newlines, allowing a construct to start or end on a
  new line. The silent `line_break` rule requires at least one newline between block items such as
  two writes in `next`.
- `outcome` matches the result expected by an `expect` clause, such as `Holds` or `Counterexample`.

### Reading a rule

A state declaration illustrates how the grammar combines required and optional parts.

```text
state_declaration ::= kw_state name state_domain? value_annotation? ;
state_domain ::= "[" expression "]" ;
value_annotation ::= ":" type_syntax ;
```

The keyword and the name are required. The domain in brackets and the type after `:` are each
optional, so all of these lines match:

```talia fragment
state phase: Phase           # kw_state name value_annotation
state count[workers]: 0..3   # kw_state name state_domain value_annotation
state published[workers]     # kw_state name state_domain, with no type
```

## Rules

The following listing mirrors every rule in `grammar/talia.pest`.

```ebnf
WHITESPACE ::= " " | "\t" | "\r" ; (* silent *)
COMMENT ::= "#" (!"\n" ANY)* ; (* silent *)
lines ::= "\n"* ; (* silent *)
line_break ::= "\n"+ ; (* silent *)
expression_input ::= SOI expression lines EOI ;
next_input ::= SOI lines next_statement lines EOI ;
next_statement ::= kw_next block_updates ;
block_updates ::= "{" lines (next_item (line_break next_item)*)? lines "}" ;
next_item ::= derived_statement | next_if | update | next_statement | fragment_application ; (* silent *)
fragment_application ::= postfix ;
update ::= target "=" expression ;
target ::= target_name prime? ("[" expression "]" prime?)* ;
target_name ::= !keyword word ("." !keyword word)* ; (* atomic *)
prime ::= "'" ;
comma ::= lines "," lines ; (* silent *)
expression ::= lines equivalence ;
equivalence ::= implication (lines equivalence_operator implication)* ;
implication ::= disjunction (lines implies_operator disjunction)* ;
disjunction ::= conjunction (lines or_operator conjunction)* ;
conjunction ::= comparison (lines and_operator comparison)* ;
comparison ::= coalesce (lines comparison_operator coalesce)* ;
coalesce ::= range (lines coalesce_operator coalesce)? ;
range ::= sum (lines range_operator sum)* ;
sum ::= product (lines additive_operator product)* ;
product ::= prefix (lines multiplicative_operator prefix)* ;
prefix ::= lines (unary | pick_expression | enabled_expression | finite_quantifier | value_quantifier | power) ;
unary ::= unary_operator prefix ;
power ::= postfix (lines power_operator prefix)? ;
pick_expression ::= kw_pick prefix ;
enabled_expression ::= kw_enabled postfix ;
value_quantifier ::= quantifier_keyword !"(" prefix ;
postfix ::= primary suffix* ;
suffix ::= record_arguments | arguments | slice_both | slice_from | slice_to | slice_all | index_suffix | position_suffix | member_suffix | prime ; (* silent *)
arguments ::= "(" (expression (comma expression)* comma?)? lines ")" ;
record_arguments ::= "(" lines record_item (comma record_item)* comma? lines ")" ;
record_item ::= copy_argument | record_field | record_pun ; (* silent *)
copy_argument ::= ".." expression ;
record_field ::= name ":" expression ;
record_pun ::= name ;
slice_both ::= "[" expression ":" expression "]" ;
slice_from ::= "[" expression ":" "]" ;
slice_to ::= "[" ":" expression "]" ;
slice_all ::= "[" ":" "]" ;
index_suffix ::= "[" expression "]" ;
member_suffix ::= "." name ;
position_suffix ::= "." number ;
primary ::= tuple_literal | parenthesized | boolean | number | string | lambda | if_expression | case_expression | temporal_expression | braced_collection | bracketed_collection | choose_expression | unreachable_expression | indexed_primed_reference | qualified_reference | reference ; (* silent *)
indexed_primed_reference ::= word index_suffix member_suffix prime ;
qualified_reference ::= word "." !keyword word prime? ; (* atomic *)
tuple_literal ::= "(" lines expression comma (expression (comma expression)* comma?)? lines ")" ;
parenthesized ::= "(" expression lines ")" ;
equivalence_operator ::= "<=>" ;
implies_operator ::= "=>" ;
or_operator ::= "||" ;
and_operator ::= "&&" ;
comparison_operator ::= "==" | "!=" | ("<=" !">") | ">=" | ("subseteq" !word_rest) | ("notin" !word_rest) | ("in" !word_rest) | ("<" !"=>") | ">" ; (* atomic *)
coalesce_operator ::= "??" ; (* atomic *)
range_operator ::= ".." ;
additive_operator ::= "+" | ("-" !("->" | ">")) | ("union" !word_rest) ; (* atomic *)
multiplicative_operator ::= "//" | "*" | "%" | ("intersect" !word_rest) ; (* atomic *)
unary_operator ::= ("!" !"=") | ("-" !("->" | ">")) ; (* atomic *)
power_operator ::= "^" ; (* atomic *)
kw_next ::= "next" !word_rest ; (* atomic *)
boolean ::= ("True" | "False") !word_rest ; (* atomic *)
name ::= !keyword word ; (* atomic *)
reference ::= !unsupported_primary word prime? ; (* atomic *)
unsupported_primary ::= ("True" | "False" | "fn" | "case" | "always" | "eventually" | "requires" | "decreases") !word_rest ; (* atomic *)
keyword ::= ("type" | "param" | "const" | "derived" | "state" | "init" | "inst" | "refines" | "fn" | "env" | "action" | "update" | "step" | "choose" | "requires" | "require" | "assert" | "next" | "let" | "if" | "when" | "else" | "invariant" | "in" | "notin" | "assume" | "case" | "temporal" | "reach" | "spec" | "scenario" | "symmetric" | "eventually" | "always" | "for" | "fair" | "decreases" | "use" | "as" | "pub" | "True" | "False" | "unreachable") !word_rest ; (* atomic *)
word ::= (ASCII_ALPHA | "_") word_rest* ; (* atomic *)
word_rest ::= ASCII_ALPHANUMERIC | "_" ; (* silent *)
number ::= ASCII_DIGIT+ ; (* atomic *)
string ::= "\"" (escape | (!("\"" | "\\" | "\n") ANY))* "\"" ; (* atomic *)
escape ::= "\\" ANY ; (* silent *)
program ::= SOI lines (module_item (line_break | &EOI))* EOI ;
module_item ::= use_declaration | instance_declaration | annotated_declaration ; (* silent *)
use_declaration ::= kw_use use_path (kw_as name)? use_selection? ;
use_path ::= ("talia:" path_segment) | (path_segment ("/" path_segment)*) ; (* atomic *)
path_segment ::= (ASCII_ALPHANUMERIC | "_" | "-")+ ; (* atomic *)
use_selection ::= star | "{" lines (star | (name (comma name)* comma?)) lines "}" ;
star ::= "*" ;
instance_declaration ::= kw_inst name instance_index? "=" name "(" lines (instance_argument (comma instance_argument)* comma?)? lines ")" instance_mapping? ;
instance_index ::= "[" name kw_in expression "]" ;
instance_argument ::= name "=" expression ;
instance_mapping ::= kw_maps "{" lines (instance_mapping_entry (line_break instance_mapping_entry)*)? lines "}" ;
instance_mapping_entry ::= qualified_name "=" expression ;
annotated_declaration ::= kw_pub? declaration ;
declaration ::= process_declaration | enum_declaration | parameter_declaration | constant_declaration | derived_declaration | state_declaration | init_declaration | function_declaration | action_declaration | update_declaration | step_declaration | assume_declaration | property_declaration | spec_declaration | scenario_declaration ; (* silent *)
outcome ::= word ; (* atomic *)
enum_declaration ::= kw_type name type_parameters? "{" lines (type_constructor (line_break type_constructor)*)? lines "}" ;
type_parameters ::= "(" lines name (comma name)* comma? lines ")" ;
type_constructor ::= name parameters? ;
parameter_declaration ::= kw_param name value_annotation? ;
constant_declaration ::= kw_const name value_annotation? "=" expression ;
derived_declaration ::= kw_derived name parameters? "=" expression ;
state_declaration ::= kw_state name state_domain? value_annotation? ;
state_domain ::= "[" expression "]" ;
init_declaration ::= kw_init (init_block | init_call) ;
init_block ::= "{" lines (init_statement (line_break init_statement)*)? lines "}" ;
init_statement ::= derived_statement | init_update | init_choose ; (* silent *)
init_choose ::= kw_choose binder_list init_block ;
init_call ::= "(" lines (init_argument (comma init_argument)* comma?)? lines ")" ;
init_update ::= target init_assign expression ;
init_argument ::= target init_argument_assign expression ;
init_assign ::= "|->" | "=" ;
init_argument_assign ::= "|->" | ":" ;
function_declaration ::= kw_fn name parameters? return_type? (line_break function_requires)? (line_break function_decreases)? lines expression_block ;
function_requires ::= kw_requires expression ;
function_decreases ::= kw_decreases expression ;
process_declaration ::= kw_process name "(" expression lines ")" kw_tracks name ":" type_name process_start? "{" lines (process_stage (line_break process_stage)*)? lines "}" ;
process_start ::= kw_start name ;
process_stage ::= name ;
action_declaration ::= kw_env? kw_action name parameters? action_block ;
update_declaration ::= kw_update name parameters action_block ;
step_declaration ::= kw_step action_block ;
assume_declaration ::= kw_assume name expression_block ;
property_declaration ::= property_keyword name expression_block ;
spec_declaration ::= kw_spec name spec_clause_block ;
spec_clause_block ::= "{" lines (spec_clause (line_break spec_clause)*)? lines "}" ;
spec_clause ::= refinement_clause | fairness_clause | action_constraint_clause | constraint_clause | view_clause | check_clause | symmetric_clause | spec_allowance | spec_expectation | run_clause ; (* silent *)
refinement_clause ::= kw_refines target_name ;
fairness_clause ::= kw_strong? kw_fair fairness_target fairness_frame? ;
fairness_target ::= postfix ;
fairness_frame ::= kw_on "(" lines name (comma name)* comma? lines ")" ;
constraint_clause ::= kw_constraint target_name ;
view_clause ::= kw_view target_name ;
action_constraint_clause ::= kw_action kw_constraint expression ;
check_clause ::= kw_check target_name (comma target_name)* comma? ;
symmetric_clause ::= kw_symmetric name (comma name)* comma? ;
spec_allowance ::= kw_allow name ;
spec_expectation ::= kw_expect outcome kw_for target_name (comma target_name)* comma? ;
run_clause ::= kw_run (name (comma name)* comma?)? ;
scenario_declaration ::= kw_scenario name "{" lines (input (line_break input)*)? lines "}" ;
input ::= qualified_name "=" expression ;
qualified_name ::= (word "." !keyword word) | name ; (* atomic *)
annotation ::= ":" type_syntax ;
value_annotation ::= ":" type_syntax ;
range_type ::= sum range_operator sum ;
return_type ::= "->" type_syntax ;
type_syntax ::= (function_type | tuple_type | range_type | type_name type_arguments?) question_mark* ;
type_name ::= !keyword word ("." !keyword word)* ; (* atomic *)
question_mark ::= "?" ;
function_type ::= kw_fn type_arguments return_type ;
tuple_type ::= "(" lines type_syntax comma (type_syntax (comma type_syntax)* comma?)? lines ")" ;
type_arguments ::= "(" lines (type_syntax (comma type_syntax)* comma?)? lines ")" ;
parameters ::= "(" lines (parameter (comma parameter)* comma?)? lines ")" ;
parameter ::= name (stage_header | annotation)? ;
stage_header ::= ":" name "[" lines stage_source (lines "->" lines stage_targets)? lines "]" ;
stage_source ::= stage_except | stage_any | stage_set | name ;
stage_except ::= stage_any "-" stage_set ;
stage_any ::= "_" !word_rest ; (* atomic *)
stage_set ::= "{" lines name (comma name)* comma? lines "}" ;
stage_targets ::= stage_set | name ;
action_block ::= "{" lines (statement (line_break statement)*)? lines "}" ;
statement ::= derived_statement | require_statement | assert_statement | let_statement | next_statement | when_statement | direct_write | inline_action | choose_statement | invocation ; (* silent *)
derived_statement ::= kw_derived name "=" expression ;
require_statement ::= kw_require expression ;
assert_statement ::= kw_assert name expression_block ;
let_statement ::= kw_let name "=" expression ;
direct_write ::= &direct_write_start update ;
direct_write_start ::= (ASCII_ALPHA | "_") (!("\n" | "=") ANY)* ("=" !"=") ; (* silent *)
inline_action ::= kw_action action_block ;
choose_statement ::= kw_choose binder_list? action_block ;
when_statement ::= kw_when expression action_block kw_else (when_statement | action_block) ;
next_if ::= kw_if expression next_write_block (kw_else (next_if | next_write_block))? ;
next_write_block ::= "{" lines (update (line_break update)*)? lines "}" ;
binder_list ::= binder_group (comma binder_group)* ;
binder_group ::= binder_pattern (comma binder_pattern)* kw_in expression ;
binder_pattern ::= tuple_pattern | constructor_pattern | name ;
invocation ::= !statement_keyword expression ;
statement_keyword ::= ("derived" | "require" | "assert" | "let" | "next" | "action" | "choose" | "when" | "if" | "else") !word_rest ; (* atomic *)
expression_block ::= "{" lines ((let_statement | derived_statement) line_break)* expression lines "}" ;
lambda ::= kw_fn parameters? return_type? expression_block ;
if_expression ::= kw_if expression expression_block kw_else (if_expression | expression_block) ;
case_expression ::= kw_case expression "{" lines (case_arm (line_break case_arm)*)? lines "}" ;
case_arm ::= pattern "->" arm_body ;
pattern ::= tuple_pattern | constructor_pattern | word ;
tuple_pattern ::= "(" lines pattern comma (pattern (comma pattern)* comma?)? lines ")" ;
constructor_pattern ::= name "(" lines (pattern_item (comma pattern_item)* comma?)? lines ")" ;
pattern_item ::= pattern_rest | pattern_field ; (* silent *)
pattern_field ::= name (":" pattern_binding)? ;
pattern_binding ::= word ; (* atomic *)
pattern_rest ::= ".." ;
arm_body ::= expression_block | expression ; (* silent *)
temporal_expression ::= temporal_keyword expression_block ;
braced_collection ::= "{" lines (map_comprehension | set_filter | set_image | map_literal | set_literal) lines "}" ;
map_comprehension ::= binder_list "|->" pipe_body ;
set_filter ::= binder_list "|" pipe_body ;
set_image ::= expression kw_for binder_list ("|" pipe_body)? ;
pipe_body ::= expression_block | expression ; (* silent *)
map_literal ::= ":" | map_spread (comma map_entry)* comma? | map_entry (comma map_entry)* comma? ;
map_spread ::= ".." expression ;
map_entry ::= expression ":" expression ;
set_literal ::= (expression (comma expression)* comma?)? ;
choose_expression ::= kw_choose (!"\n" ANY)* ;
unreachable_expression ::= kw_unreachable arguments? ;
bracketed_collection ::= "[" lines (list_filter | list_image | list_literal) lines "]" ;
list_filter ::= binder_list "|" pipe_body ;
list_image ::= expression kw_for binder_list ("|" pipe_body)? ;
list_literal ::= (expression (comma expression)* comma?)? ;
finite_quantifier ::= quantifier_keyword binder_list expression_block ;
kw_expect ::= "expect" !word_rest ; (* atomic *)
kw_allow ::= "allow" !word_rest ; (* atomic *)
kw_fair ::= "fair" !word_rest ; (* atomic *)
kw_strong ::= "strong" !word_rest ; (* atomic *)
kw_on ::= "on" !word_rest ; (* atomic *)
kw_run ::= "run" !word_rest ; (* atomic *)
kw_symmetric ::= "symmetric" !word_rest ; (* atomic *)
kw_constraint ::= "constraint" !word_rest ; (* atomic *)
kw_view ::= "view" !word_rest ; (* atomic *)
kw_check ::= "check" !word_rest ; (* atomic *)
kw_in ::= "in" !word_rest ; (* atomic *)
kw_process ::= "process" !word_rest ; (* atomic *)
kw_tracks ::= "tracks" !word_rest ; (* atomic *)
kw_start ::= "start" !word_rest ; (* atomic *)
kw_for ::= "for" !word_rest ; (* atomic *)
kw_type ::= "type" !word_rest ; (* atomic *)
kw_param ::= "param" !word_rest ; (* atomic *)
kw_const ::= "const" !word_rest ; (* atomic *)
kw_derived ::= "derived" !word_rest ; (* atomic *)
kw_state ::= "state" !word_rest ; (* atomic *)
kw_init ::= "init" !word_rest ; (* atomic *)
kw_inst ::= "inst" !word_rest ; (* atomic *)
kw_maps ::= "maps" !word_rest ; (* atomic *)
kw_refines ::= "refines" !word_rest ; (* atomic *)
kw_fn ::= "fn" !word_rest ; (* atomic *)
kw_requires ::= "requires" !word_rest ; (* atomic *)
kw_decreases ::= "decreases" !word_rest ; (* atomic *)
kw_env ::= "env" !word_rest ; (* atomic *)
kw_action ::= "action" !word_rest ; (* atomic *)
kw_update ::= "update" !word_rest ; (* atomic *)
kw_step ::= "step" !word_rest ; (* atomic *)
kw_assume ::= "assume" !word_rest ; (* atomic *)
kw_spec ::= "spec" !word_rest ; (* atomic *)
kw_scenario ::= "scenario" !word_rest ; (* atomic *)
kw_use ::= "use" !word_rest ; (* atomic *)
kw_as ::= "as" !word_rest ; (* atomic *)
kw_pub ::= "pub" !word_rest ; (* atomic *)
kw_require ::= "require" !word_rest ; (* atomic *)
kw_assert ::= "assert" !word_rest ; (* atomic *)
kw_let ::= "let" !word_rest ; (* atomic *)
kw_choose ::= "choose" !word_rest ; (* atomic *)
kw_unreachable ::= "unreachable" !word_rest ; (* atomic *)
kw_pick ::= "pick" !word_rest &(" "+ pick_operand) ; (* atomic *)
pick_operand ::= !(("in" | "union" | "minus" | "intersect" | "div" | "subseteq" | "for" | "else") !word_rest) (ASCII_ALPHA | "_" | ASCII_DIGIT | "{" | "(") ; (* silent *)
kw_enabled ::= "enabled" !word_rest &(" "+ enabled_operand) ; (* atomic *)
enabled_operand ::= (ASCII_ALPHA | "_") ; (* silent *)
kw_if ::= "if" !word_rest ; (* atomic *)
kw_when ::= "when" !word_rest ; (* atomic *)
kw_else ::= "else" !word_rest ; (* atomic *)
kw_case ::= "case" !word_rest ; (* atomic *)
property_keyword ::= ("invariant" | "temporal" | "reach") !word_rest ; (* atomic *)
temporal_keyword ::= ("always" | "eventually") !word_rest ; (* atomic *)
quantifier_keyword ::= ("all" | "any") !word_rest ; (* atomic *)
```

## Layout and line breaks

Newlines separate declarations, statements, writes, constructors, case arms,
scenario inputs, and spec clauses. Commas separate arguments, parameters,
record fields, collection elements, and clause target lists. Semicolons are not
separators.

A postfix call, index, slice, or member access stays on the same line as the
value before it. An infix operator may begin or end a continuation line. For a raw
line break inside a string, the parser reports `string not closed on this line`.

The meaning of braces depends on what precedes them. After a case arm's `->`, braces always
start a block. To return a set from that block, write `True -> { {1, 2} }`. The same distinction
applies in other expressions.

- After quantifier binders, braces always start the body block: `all x in xs { x > 0 }`.
- After a comprehension delimiter (`|` or `|->`), braces likewise start an expression block:
  `{k in keys |-> { k * 2 }}`.
- A block contains zero or more `let` lines and one final value. Its bindings are not visible
  outside it.
- With no binders, a brace starts the collection operand: `all {left, right}` and
  `all {x in xs | p}` consume sets of Booleans.

A set or list image may include a filter after its domain:
`{value for item in items | predicate}` or
`[value for item in items | predicate]`. It filters the domain first and then
maps the surviving items. The filter is written with `|`, and `if` is not accepted in its place.

A binder list contains comma-separated binders:

- Names before one `in` share a domain, so `left, right in values` binds both names over `values`.
- A later domain may read earlier names: `x in 0..3, y in x..3`.
- Constructor and tuple patterns are single binders, so commas inside their parentheses belong to the
  pattern: `Accept(ballot, value) in messages` is one binder.
- Binder lists are accepted by `all`, `any`, `choose`, set and list images, set and list filters,
  and maps from keys.
- For a multi-binder filter or map, the result element or key is the tuple of bound values in
  binder order: `{x in a, y in b | x < y}` is a set of `(x, y)` tuples.
- List products use left-to-right nested iteration and retain duplicates.

## Operator precedence and associativity

From weakest to strongest:

| Level | Operators | Associativity | Grammar rule |
| --- | --- | --- | --- |
| 1 | `<=>` | left | `equivalence` |
| 2 | `=>` | none | `implication` |
| 3 | `\|\|` | left | `disjunction` |
| 4 | `&&` | left | `conjunction` |
| 5 | `==`, `!=`, `<`, `>`, `<=`, `>=`, `in`, `notin`, `subseteq` | none | `comparison` |
| 6 | `??` | right | `coalesce` |
| 7 | `..` | left | `range` |
| 8 | `+`, `-`, `union` | left | `sum` |
| 9 | `//`, `*`, `%`, `intersect` | left | `product` |
| 10 | `!`, `-` | prefix | `unary` |
| 11 | `^` | right | `power` |
| 12 | `f(args)`, `x[key]`, `x.name` | postfix | `postfix` |

Implications and comparisons cannot be chained, so write either `p => (q => r)`
or `(p => q) => r`. Parenthesize a Boolean comparison when comparing
its result, or join related comparisons with `&&`. Mixed set operators also
require explicit parentheses.

A `??` mixed with another operator without parentheses:

| Mix | Example | `talia check` | `talia fmt` |
| --- | --- | --- | --- |
| With a tighter binary operator | `o ?? 1 + 2` | A warning | Adds the parentheses: `o ?? (1 + 2)` |
| With a comparison or a looser Boolean operator | `o ?? 1 == 2` | An ambiguity error | Leaves the text unchanged |

## Reserved words

### Globally reserved words

| Word | Introduces |
| --- | --- |
| `action` | An action declaration or inline action. |
| `always` | A temporal operator. |
| `as` | A module namespace alias. |
| `assume` | An assumption. |
| `assert` | A named action assertion. |
| `case` | Pattern matching. |
| `choose` | Nondeterministic choice. |
| `const` | A constant. |
| `derived` | A named expression over state. |
| `decreases` | A recursive function measure. |
| `env` | An environment-owned action. |
| `eventually` | A temporal operator. |
| `fair` | A weak-fairness clause. |
| `False` | The false literal. |
| `fn` | A function or callback. |
| `for` | Set image and expectation targets. |
| `if` | A value or write conditional. |
| `in` | Membership and binders. |
| `init` | Initial assignments. |
| `inst` | A stateful module instance. |
| `invariant` | A safety property. |
| `let` | A local binding. |
| `notin` | Negated membership. |
| `else` | A fallback branch. |
| `next` | A simultaneous update. |
| `param` | A scenario parameter. |
| `pub` | A package-visible declaration. |
| `reach` | A reachability property. |
| `refines` | A mapped-instance refinement clause. |
| `require` | An action guard. |
| `requires` | A recursive function precondition. |
| `scenario` | Scenario data. |
| `spec` | Execution clauses. |
| `state` | State declaration. |
| `step` | Top-level action selection. |
| `symmetric` | Symmetry sets for a spec. |
| `temporal` | A temporal property. |
| `True` | The true literal. |
| `type` | Enum, record, or message type. |
| `unreachable` | A place that no state may reach, `unreachable("text")`. |
| `update` | Reusable writes. |
| `use` | A module import. |
| `when` | A guarded action split. |

`state`, `init`, and `step` are keywords, not values.

### Contextual words

| Word | Keyword position |
| --- | --- |
| `all` | Finite universal quantifier. |
| `allow` | Spec allowance clause. |
| `any` | Finite existential quantifier. |
| `check` | Spec property-selection clause. |
| `constraint` | Spec state- or action-constraint clause. |
| `enabled` | Prefix action-enabledness predicate before an operand on the same line. |
| `maps` | A mapped instance's abstract-state mapping after the instance arguments. |
| `expect` | Spec expectation clause. |
| `on` | Fairness frame. |
| `pick` | Prefix operator before a set operand on the same line. |
| `process` | Start of a process declaration. |
| `run` | Scenario-selection clause. |
| `start` | Start stage in a process declaration header. |
| `strong` | Strong-fairness clause. |
| `tracks` | Stage state in a process declaration header. |
| `view` | Spec state-view clause. |

### Builtin names

| Name | Role |
| --- | --- |
| `_` | Wildcard and unused binder. |
| `all` | Finite quantifier function. |
| `any` | Finite quantifier function. |
| `Bool` | Type name. |
| `Int` | Type name. |
| `List` | Type constructor. |
| `Map` | Type constructor. |
| `Set` | Type constructor. |
| `String` | Type name. |
| `Type` | Module type-parameter kind. |

## Standard library signatures

| Signature | Meaning |
| --- | --- |
| `min(a: Int, b: Int) -> Int` | Smaller integer. |
| `max(a: Int, b: Int) -> Int` | Larger integer. |
| `min(values: Set(T) or List(T)) -> T` | Smallest element. An empty collection is an error. |
| `max(values: Set(T) or List(T)) -> T` | Largest element. An empty collection is an error. |
| `int.abs(value: Int) -> Int` | Absolute value. |
| `int.div(a: Int, divisor: Int) -> Int` | Floor division. The divisor must be positive. |
| `int.mod(a: Int, divisor: Int) -> Int` | Integer modulo. |
| `int.pow(base: Int, exponent: Int) -> Int` | Integer power. The exponent must be non-negative, and `0 ^ 0` is undefined. |
| `all(items: Set(T), predicate: fn(T) -> Bool) -> Bool` | Universal quantifier callback. The prefix `all values` form accepts `Set(Bool)` or `List(Bool)`. |
| `any(items: Set(T), predicate: fn(T) -> Bool) -> Bool` | Existential quantifier callback. The prefix `any values` form accepts `Set(Bool)` or `List(Bool)`. |
| `set.empty() -> Set(T)` | Empty set. |
| `set.of(values: T...) -> Set(T)` | Set of arguments. |
| `set.range(low: Int, high: Int) -> Set(Int)` | Inclusive range. |
| `set.insert(set: Set(T), value: T) -> Set(T)` | Add an element. |
| `set.remove(set: Set(T), value: T) -> Set(T)` | Remove an element. |
| `set.contains(set: Set(T), value: T) -> Bool` | Membership. |
| `set.is_empty(set: Set(T)) -> Bool` | Empty test. |
| `set.union(a: Set(T), b: Set(T)) -> Set(T)` | Union. |
| `set.intersect(a: Set(T), b: Set(T)) -> Set(T)` | Intersection. |
| `set.difference(a: Set(T), b: Set(T)) -> Set(T)` | Difference. |
| `set.is_subset(a: Set(T), b: Set(T)) -> Bool` | Subset test. |
| `set.filter(set: Set(T), keep: fn(T) -> Bool) -> Set(T)` | Filter. |
| `set.map(set: Set(T), value: fn(T) -> U) -> Set(U)` | Set image. |
| `set.size(set: Set(T)) -> Int` | Cardinality. |
| `set.subsets(set: Set(T)) -> Set(Set(T))` | Power set. |
| `set.pick(set: Set(T)) -> T` | One fixed element of the set; the long form of `pick`. |
| `set.to_list(set: Set(T)) -> List(T)` | Elements in value order. |
| `set.max(set: Set(T)) -> T` | Largest element. The empty set is an error. |
| `set.min(set: Set(T)) -> T` | Smallest element. The empty set is an error. |
| `map.from_keys(keys: Set(K), value: fn(K) -> V) -> Map(K, V)` | Map from keys. |
| `map.insert(map: Map(K, V), key: K, value: V) -> Map(K, V)` | Insert or replace. |
| `map.keys(map: Map(K, V)) -> Set(K)` | Key set. |
| `map.size(map: Map(K, V)) -> Int` | Key count. |
| `map.sum_on(map: Map(K, Int), keys: Set(K)) -> Int` | Sum of the values at the keys. The empty set sums to 0 and a missing key raises an error. |
| `list.empty() -> List(T)` | Empty list. |
| `list.of(values: T...) -> List(T)` | List of arguments. |
| `list.append(list: List(T), value: T) -> List(T)` | Append one value. |
| `list.concat(a: List(T), b: List(T)) -> List(T)` | Concatenate. |
| `list.first(list: List(T)) -> T` | First element. |
| `list.rest(list: List(T)) -> List(T)` | Tail. |
| `list.length(list: List(T)) -> Int` | Length. |
| `list.is_empty(list: List(T)) -> Bool` | Empty test. |
| `list.contains(list: List(T), value: T) -> Bool` | Membership. |
| `list.filter(list: List(T), keep: fn(T) -> Bool) -> List(T)` | Ordered filter that retains duplicates. |
| `list.map(list: List(T), value: fn(T) -> U) -> List(U)` | Ordered image that retains duplicates. |
| `list.is_prefix(prefix: List(T), list: List(T)) -> Bool` | Whether `prefix` is a prefix of `list`. |
| `list.is_strict_prefix(prefix: List(T), list: List(T)) -> Bool` | Prefix test requiring a shorter prefix. |
| `list.remove_at(list: List(T), index: Int) -> List(T)` | Remove the zero-based position. Out-of-range indices are errors. |
| `list.remove_all(list: List(T), value: T) -> List(T)` | Remove every occurrence of a value. |
| `list.longest_common_prefix(lists: Set(List(T))) -> List(T)` | Longest common prefix. The empty set is an error. |
| `list.to_set(list: List(T)) -> Set(T)` | Elements without order or duplicates. |
| `list.index_of(list: List(T), value: T) -> Int` | First zero-based index. An absent value is an error. |
| `list.rotate(list: List(T), offset: Int) -> List(T)` | Left rotation by a mathematical-modulo offset. |
| `list.rotations(list: List(T)) -> Set((Int, List(T)))` | Every `(offset, rotation)` pair. |
| `list.lex_leq(a: List(Int), b: List(Int)) -> Bool` | Lexicographic less-than-or-equal. |
| `list.permutations(values: Set(T)) -> Set(List(T))` | Every sequence containing each set element once. |
| `list.bounded(values: Set(T), n: Int) -> Set(List(T))` | Every list over `values` with length `0..n`. A negative bound is an error. |
| `list.max(list: List(T)) -> T` | Largest element. The empty list is an error. |
| `list.min(list: List(T)) -> T` | Smallest element. The empty list is an error. |
| `option.unwrap_or(option: Option(T), default: T) -> T` | Option value or fallback. `??` is the shorthand. |
| `option.has_value(option: Option(T)) -> Bool` | Whether the option is `Some`. |
| `option.map(option: Option(T), transform: fn(T) -> U) -> Option(U)` | Transform the value when present. |

Two library calls have a short form of their own:

```talia fragment
const scores = {1: 10, 2: 20}
const added = {..scores, 3: 30}              # the map update form
const same = map.insert(scores, 3, 30)       # the same map, with the library call
const maybe = Some(5)
const value = maybe ?? 0                     # the option value, or 0 for None
const same_value = option.unwrap_or(maybe, 0) # the long form of ??
```

## Built-in value forms

| Form | Meaning |
| --- | --- |
| `{a, b}`, `{}` | Set literal. |
| `[a, b]`, `[]` | List literal. |
| `{key: value}`, `{:}` | Map literal. |
| `{..map, key: value}` | Map update. |
| `{key in keys \|-> value}` | Map from keys. |
| `{item in items \| predicate}` | Set filter. |
| `{value for item in items, other in others}` | Set image over one or more binders. |
| `[item in items \| predicate]` | List filter. |
| `[value for item in items, other in others]` | List image over one or more binders. |
| `all item in items, other in others { predicate }` | Finite universal quantifier. |
| `any item in items, other in others { predicate }` | Finite existential quantifier. |
| `all values`, `any values` | Quantify over a `Set(Bool)` or `List(Bool)`. |
| `value ?? fallback` | Option value or fallback; right-associative. |
| `T?` | `Option(T)` in any type position. Suffixes may repeat. |
| `Some(payload)` in a pattern | Positional binding for the only field. Multi-field constructors require named patterns. |
| `option.value` | Payload access after control-flow narrowing has proved the option is not `None`. |

## Permissiveness audit

These decisions are part of the v1 grammar and have focused parser tests.

### Line breaks and lookahead

| Id | Case | Example | Parser | Decision |
| --- | --- | --- | --- | --- |
| L1 | Expression after `=` | `const x =\n  1` | accepts | An expression may start on the next line. |
| L2 | Infix continuation | `const x = 1\n  + 2` | accepts | Infix operators may continue a line. |
| L3 | Postfix call on next line | `const x = f\n  (1)` | rejects | Postfix syntax stays attached. |
| L4 | Multiline binder list | `const x = all id in s,\n  other in t { True }` | accepts | A binder list may wrap after a comma. |
| L5 | Comma between writes | `step { next { x' = 1, y' = 2 } }` | rejects | Writes are line-separated. |
| L6 | Raw string line break | `const x = "a\nb"` | rejects | A string ends on its source line. |

### Keywords used as identifiers

| Id | Case | Example | Parser | Decision |
| --- | --- | --- | --- | --- |
| K1 | Reserved binding | `state next` | rejects | Reserved words cannot bind names. |
| K2 | Reserved value | `const x = next` | rejects | Reserved words are not values. |
| K3 | `state` as value | `const x = state` | rejects | `state` is a keyword, not a value. |
| K4 | `init` as value | `const x = init` | rejects | `init` is a keyword, not a value. |
| K5 | `step` as value | `const x = step` | rejects | `step` is a keyword, not a value. |
| K6 | Contextual binding | `const expect = 1` | accepts | Contextual words bind outside their keyword position. |

### Other recognized-but-invalid forms

| Id | Case | Example | Parser | Decision |
| --- | --- | --- | --- | --- |
| P1 | Chained equality | `const x = 1 == 2 == 3` | rejects | Comparisons cannot chain. |
| P2 | Leading-zero integer | `const x = 007` | accepts | Decimal spelling is preserved. |
| P3 | Empty enum | `type T {}` | accepts | The checker requires a constructor. |
| P4 | Expression as step line | `step { 1 + 2 }` | accepts | The checker names the required action call. |
| P5 | Repeated record copy | `const x = R(..r, ..s)` | rejects | One copy source is allowed. |
| P6 | Pipeline operator | `const x = 1 \|> max(2)` | rejects | Pipelines are not language syntax. |

## How this page is tested

The tests in `tests/it/parser/grammar.rs` compare the documented syntax with the implementation.
They enforce four requirements.

- Every Pest rule has a matching entry in [Rules](#rules), with no extra or outdated entries.
- The precedence table agrees with the parser.
- The grammar, editor syntax, formatter and language server agree on reserved words and
  operators.
- Library signatures match the checker's built-in table.
