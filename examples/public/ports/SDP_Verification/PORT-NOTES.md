# SDP_Verification port notes

Both models are ported as scenarios of `model.tal`. Native runs of `talia check model.tal`:
scenario `sdp_attack_new_solution_spec` has 2,881 states and 6,825 transitions, and its seven properties and the
types and ranges check hold. Scenario `sdp_attack_spec` has 7,995 states and 22,907 transitions, with a
counterexample for `data_access_safe_law` and for `svr_hiden_property`.

## Layout

| File | Upstream |
| --- | --- |
| `model.tal` | both `MC.tla` wrappers, both `MC.cfg` files (scenarios, fairness, properties) |
| `spa_attack_new.tal` | `SDP_Attack_New_Solution_Spec/SPA_Attack_New.tla` |
| `spa_attack.tal` | `SDP_Attack_Spec/SPA_Attack.tla` |
| `sdp_common.tal` | the types and operators the two modules have in common |

The `.pptx`, `Comment.txt` and `.PNG` files are documentation, not modules.

## Deliberate differences

| What | Why | Upstream lines |
| --- | --- | --- |
| Both machines are in one model, as instances `new` and `old`. `param new_solution` picks which one steps. The other stays at its initial state, so it adds no states. The two invariants are conjunctions over both instances (the idle one satisfies them at init). Each temporal property reads the instance that steps. | Loaded files share one `init`/`step` and one set of state names, and the two `.cfg` models need two different machines. | `SPA_Attack_New.tla` 1143-1160, `SPA_Attack.tla` 1133-1150 |
| Constants are params of each module, bound per scenario to the `.cfg` values. `ClientCfg`, `SDPSvrCfg`, `SvrCfg` and `AttackerCfg` are record params (`ClientConfig`, `Endpoint`, `AttackerConfig`). | A scenario accepts trivial record literals. `LoginID` is an `Int`, as in the `.cfg` (the `@type` comment says String). | both `.tla` 17-45; both `MC.tla` |
| Strings that only take a few values are enums: `Type` is `origin`, `Flg` is `flag`, `State` is `tcp_state`, `uState` is a per-module enum, `"Work"`/`"Listen"` is `Mode`, `protocol`/`action` of a rule are `Tcp`/`Accept`, `op` is `Add`/`Del`. `MsgID` stays the string `"SPA_AUTH"`. `Type`, `State` and `action` are keywords or clash with a field of `AclRule`, hence `origin`, `tcp_state`, `acl_action`. | The values and the equalities are the same. | both `.tla` variable declarations |
| `DataKnowledge` is a `Set(Knowledge)`, where `Knowledge` is `Seen(packet)` or `Spa(msg)`. | `AttackerProbeSvr` assigns `DataKnowledge' = AuthKnowledge \ {CHOOSE x \in DataKnowledge: TRUE}`, a set of SPA messages, to a variable that `AttackerSniffDataChannel` fills with data packets. TLA+ is untyped, and Talia is typed. After a probe the variable holds SPA messages (minus the chosen one if it was already one), and a later probe reads `dIP`/`dPort` of either kind. `{Spa(m) for m in auth_knowledge \| Spa(m) != chosen}` is that set. | `SPA_Attack_New.tla` 1038-1051, `SPA_Attack.tla` 1028-1041 |
| `uAuthSession' = uAuthSession \cup {Head(AuthChannel')}` is kept as is. The port takes `list.first` of the channel after the append, which is the new message only when the channel was empty. | This follows the upstream behavior. | `SPA_Attack_New.tla` 396, `SPA_Attack.tla` 379 |
| `CHOOSE` is `pick` (`SelLocalPort`, `GetKey`, `GetMatchLink`, `SYN_Timeout_Lnk`, `LatestAuthSession`, `Get_aSession4Battck`, `CHOOSE x \in AuthKnowledge: TRUE`, the `SUBSET` choices of `SelectNewAuthMsg` and `SelectNewDataMsg`). The three equal `CHOOSE x \in AuthKnowledge: TRUE` of one action are one `let`. | `pick` is TLC's `CHOOSE`. The records and sets that are chosen from are Talia records and message constructors, so the element TLC picks first can differ from the upstream run, and with it the reachable states. The native run of the port gives 2,881 states; the count of the upstream run was not compared with it. | `SPA_Attack_New.tla` 327, 493, 848, 886, 939-941, 974-976 |
| Operators over several record types are one operator per type (`has_match_user_link`, `has_match_server_link`, `has_match_attacker_link`, ...), or take the four tuple as integers (`acl_match_4tuple`, `with_drop_pkts`). | TLA+ field access is structural, and Talia records are nominal. | `HasMatchLink`, `GetMatchLink`, `AclMatch4Tuple`, `WithDropPkts` |
| A guard that applies a partial operator (`Head`, `CHOOSE`) after a test is one `require` joined with `&&`, and a `let` of a partial value comes after the `require`. | TLC stops at the first false conjunct. This form keeps the partial operator from being applied to an empty channel or set. | every action |
| `IF ... THEN ... ELSE` that chooses which variables are written is `when ... else`. `UNCHANGED` is omitted. | Frames are automatic. | `SDPSvrProcSpaAuthEx`, `FwProcEndPointAccess*`, `ServerRcvTCPSyn` |
| The properties are `derived` values of each module (the formula inside `<>[]`), with the `temporal` and `invariant` declarations in `model.tal`. `Cardinality` is `.size`. Sequences are zero-based. | Properties are checked per job. The temporal properties must read only the instance that steps. | both `.tla`, from `DataAccessSafeLaw` |
| `EndPointBuildTcpAckPkt(p, t)` is two operators, `user_build_tcp_ack_pkt` and `attacker_build_tcp_ack_pkt`, and the `Knowledge` case is inlined in `attacker_probe_svr`. | Kept as in the port; see the section below. | `SPA_Attack_New.tla` 433-440 |
| Spec `attack_spec` expects `Counterexample` for `data_access_safe_law` and `svr_hiden_property`. The other six keep the default `Holds`. | The manifest result is "safety failure". The attacker shares the user's IP (`NAT_FLAG`), so the 3 tuple rule lets it probe the server, which `DataAccessSafeLaw` forbids. `svr_hiden_property` is violated: no action removes an `ESTABLISHED` attacker link, so after the attack the body of `<>[]` stays false, and the lasso stutters in a state with no enabled action, which weak fairness allows. `talia check model.tal --scenario sdp_attack_spec` (native, 1 s) gives 7,995 states and 22,907 transitions. `talia check model.tal --scenario sdp_attack_spec --engine tlc --property NAME --max-millis 50000`, one property at a time, finishes for three properties: `spa_safe_law` holds (7,995 states), `data_access_safe_law` has a counterexample (526 states: TLC stops at the first violation) and `svr_hiden_property` has a counterexample (its state count changes from run to run, because TLC stops at the first violation), the same verdicts as native. The other temporal properties (`spa_available_property`, `spa_anti_dos_property`, `user_access_avail_property`, `fw_rule_consistent_property`, `fw_correct_property`) were not rerun on TLC: each did not end in 50 s. `--engine parity` for this scenario is not repeatable: TLC uses the whole time budget and the native half may not run. For `sdp_attack_new_solution_spec`, TLC gives 2,881 states, the same as native, and `spa_safe_law` and `data_access_safe_law` hold on both. | `SPA_Attack.tla` 1157-1160, `SvrHidenProperty` |
| `UsrBuildTcpSynPkt`, `LatestAuthSession`, `SYN_Timeout_Lnk` are zero-argument `fn`s, not `derived`. | They are partial, and a `derived` could be evaluated in a state where the set is empty. | `SPA_Attack_New.tla` 365-372, 493; `SPA_Attack.tla` 392-401 |

## A function over a type of the same imported file

A function declared in an imported file (or in an instantiated module) can use a
parameter of a type declared in the same file as a constructor field value, or as a
`case` subject. A minimal example:

```
// tmpo.tal
type K {
  P(n: Int)
  Q(n: Int)
}
fn num(x: K) -> Int {
  case x {
    P(n: a) -> a
    Q(n: b) -> b
  }
}

// main file
use tmpo *
state k: K
init { k = P(n: 1) }
action a { next { k' = Q(n: num(k)) } }
step { choose { a } }
```

`talia validate` and `talia check` accept this example ("2 states, 2 transitions") and
`fn mk(p: Pk, t: Org) -> Pk { Pk(o: t) }`. The port keeps the two operators and the
inlined `Knowledge` case of the table above.

## Local xor

`encrypt` in `sdp_common.tal` uses a local recursive `xor`, not `bits.xor`. With `bits.xor(5, 3)` in an instantiated
module the value is 6, and with `bits.xor` in `encrypt` (and `use talia:bits`) the two scenarios give the same results.
The port keeps its local `xor`.
