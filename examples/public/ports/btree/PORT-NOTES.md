# btree port notes

## Two entry files

Talia allows one `init` and one `step` per loaded model, so the two model-bearing
modules are separate entries: `model.tal` (MCbtree.tla over btree.tla; scenario
`mc_btree`) and `kvstore.tal` (kvstore.tla; scenario `kvstore`). Validate each
separately.

## Not covered

`btree.tla` lines `Mapping == INSTANCE kvstore WITH dict <- ..., state <- ...` and
`Refinement == Mapping!Spec` (the refinement of kvstore). `MCbtree.cfg` lists
`\* PROPERTY` / `\* Refinement` as comments, so no model checks the refinement, and it is not ported.

## Deliberate differences (same behaviour)

- `NIL`, `MISSING` and the string/NIL mixtures become enum constructors (`NilOp`,
  `NilArgs`, `NilRet`, `Missing`) and `Option(Int)`/`Option(Val)` (`None` is NIL).
  `ret` is the enum `Ret` (`Value(val)`, `Ok`, `Error`, `Missing`, `NilRet`).
  `state` is a keyword, so the `state` variable is `phase` (type `Phase`).
- `FindLeafNode` is recursive on the tree. Talia needs a termination measure, so `FindLeafNode`
  takes a `fuel` argument starting at `max_node` (a tree of at most `max_node`
  nodes has depth below that). The result is the same on every reachable state.
- `Init`'s `root = ChooseFreeNode` is `pick nodes` (an init value cannot read state;
  every node is free initially, so both choose the same node).
- `ChildNodeFor` is written with nested `if` so `Max` of an empty key set and the
  `CHOOSE` of the next key are only evaluated where TLC's lazy `\/`/`LET` evaluates
  them. `WhichToSplit` likewise evaluates `ParentOf` only for a non-root node.
- `ParentKeyOf` is evaluated only in the not-last branch of `SplitLeaf`.
- `args[1]` / `args[2]` are `args_key` / `args_val`. Their fallback value for
  `NilArgs` (and `args_val` on a one-key tuple) is never reached because the
  actions that read them are only enabled after a request set `args`.
- `WF_op(\E key \in Keys: GetReq(key))` is `fair get_req on (op)`. `get_req`
  chooses its key inside the action, so fairness covers the whole disjunction.
  kvstore's `WF_op(\E k \in Keys: DeleteReq(k))` is `fair delete_req on (op)`. No
  .cfg checks a temporal property.
- The ASSUMEs about `Keys`/`Nodes`/`MaxOccupancy` are `assume` blocks;
  `StatesAreDistinct` is true by construction of the `Phase` enum, and
  `IsStrictlyTotallyOrderedUnder(<, Keys)` uses `relation.is_strict_total_order`.
- `TypeOk` is `type_ok`. It does not repeat the conjuncts that the declared types
  guarantee. kvstore's `Keys = {"A", "B", "C"}` stay strings.
- `SPLIT_INNER` is a `Phase` constructor with no action handling it, as upstream.
