# NanoBlockchain port notes

One entry file, `model.tal`, ports `MCNano.tla` and the `Nano.tla` it INSTANCEs.
Scenarios `nano_small`, `nano_medium`, `nano_large` are the three `.cfg` files.

## Not covered

| What | Upstream | Why |
| --- | --- | --- |
| `THEOREM Safety` | `MCNano.tla` 122, `Nano.tla` 410 | It is a proof statement, and no cfg uses it. |
| `BalanceInvariant`, `SumBag`, `TopBlock` as a property | `Nano.tla` 178-187, 252-269 | No cfg lists it (`SafetyInvariant` is only `CryptographicInvariant`). `top_block`, `account_balances` and a `derived balance_invariant` are ported but nothing checks them, so the result is not changed. |

## Deliberate differences

- `KeyPair` and `Ownership` (`MCNano.tla` 77-88) are `CHOOSE`n surjections. They are `key_pair` and `ownership` over the sorted key lists: the i-th private key pairs with the i-th public key, and the i-th node owns private key `i mod |PrivateKey|`. All models have 2 keys and 2 nodes, so these are bijections. TLC's choice is another bijection, which only renames keys, so the state graph is isomorphic.
- `NoBlock`, `NoHash` are `None` of an `Option` type instead of `CHOOSE x : x \notin S`.
- `PublicKeyOf`, `BalanceAt` (`Nano.tla` 140-146, 156-176): `BalanceAt` and `ValueOfSendBlock` are mutually recursive and Talia rejects that, so `ValueOfSendBlock` is inlined. Both recursions take a `fuel` argument, set to `|Hash|`, as the `decreases` measure. Block chains name earlier-defined hashes, so the chain is shorter than `|Hash|`.
- Reading a field of `NoBlock` is an error in TLC. In the port the matching branches call `pick` on an empty set, which is also a located runtime error.
- Block "type" strings are the constructors of `Block`.
