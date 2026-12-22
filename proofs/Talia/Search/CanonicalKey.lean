/-!
# The canonical key of a state under symmetry (`src/explore/symmetry/encode.rs`)

The native search stores a symmetric state under a key: the least encoding of the renamed
copies of the state over the symmetry group `G`. The earlier code built each renamed copy
(`permute_value`) and encoded it (`encode_value`). Its replacement writes the bytes without
building the copy (`encode_permuted`), and orders the members of a set and the pairs of a map
by their renamed values (`cmp_permuted`). This file models both and proves that they give the
same key, and that equal keys mean one orbit, under the hypotheses below.

The replacement was merged first. After a later change, the production `canonical_from`
uses dense encoding and can prune candidate renamings; the algorithm modelled here is retained
as the test-only `canonical_reference`. This file does not prove the dense encoder, pruning,
or their correspondence to that reference. It imports nothing; it uses no Mathlib.

## The theorems

1. `cmpPermuted_eq`: `cmpPermuted r a b = cmpV (permute r a) (permute r b)`.
2. `encodePermuted_eq`: `encodePermuted E r v = encode E (permute r v)` (the safety statement).
3. `canonical_key`: the key that `canonicalFrom` returns is `encodeState E (permuteState r s)`
   for a member `r` of `G`, and no member of `G` gives a smaller byte list.
4. `key_sound`: two states with equal keys are renamed copies of each other by a member of `G`.
5. `key_complete`: two states of one orbit get equal keys.
6. `encodePermuted_id` and `permute_id`: the identity gives the value itself;
   `permute_of_not_moves`: `moves r v = false → permute r v = v`.
Also: `cmpV_lawful` (the derived order is a total order), `cmpPermuted_total` (`cmp_permuted`
is a total order on well-formed values), `members_unique` and `pairs_unique` (every correctly
sorted arrangement equals the sort of the model), `permute_wf`, `permute_left_inv`,
`permute_inj`, `permute_comp`.
Hypotheses of 1 and 2: the value is `WellFormed`; the permutation `r` has a left inverse `q`
(`LInv q r`). Hypotheses of 3: `G[idx]? = some e` with `e` the identity, each member of `G` has
a left inverse, each value of the state is well formed. Hypotheses of 4 and 5: those of 3; each
member of `G` has an inverse in `G` on both sides; `G` is closed under composition; for 4 also:
`encodeState E` is injective on well-formed states.

## The variants of `Value` (`src/explore/state.rs` 12-24) and their Lean constructors

| Rust variant                                   | Lean                      | note                                   |
|------------------------------------------------|---------------------------|----------------------------------------|
| `Int(i64)`                                     | `int (n : Int)`           | order `cmpInt`; bytes `E.int`          |
| `Bool(bool)`                                   | `bool (b : Bool)`         | `false < true`; bytes `[1]`, `[2]`     |
| `String(ArenaString)`                          | `str (bytes : List Nat)`  | the UTF-8 bytes, ordered as a slice    |
| `Enum(SymbolId, usize)`                        | `enum (owner variant)`    | the only variant a permutation changes |
| `Record(SymbolId, ArenaSlice<Value>)`          | `record owner fields`     |                                        |
| `Message(SymbolId, ArenaString, ArenaSlice)`   | `message owner ctor fields` |                                      |
| `Tuple(ArenaSlice<Value>)`                     | `tuple items`             |                                        |
| `Set(ValueSet)`                                | `set members`             | strictly sorted: `WellFormed`          |
| `List(ArenaSlice<Value>)`                      | `list items`              |                                        |
| `Map(ValueMap)`                                | `map (pairs : List (Val × Val))` | two slices of equal length in Rust |
| `Function(FunctionValue)`                      | `func (id : Nat)`         | abstract (see the gaps)                |

No variant is left out. `Function` is kept only as an opaque id: neither the old nor the new
code renames it (`Value::Function(_)` is returned unchanged), and `encode_value` panics on it
(`encoding.rs` 298), so no state that reaches a key holds one.

## What the file assumes about `encode_value` (checked by reading `encoding.rs` 233-300)

`encode` is written by structure, line by line: the tag byte (0 int, 1 false, 2 true, 3 string,
4 enum, 5 set, 6 map, 7 record, 8 list, 9 message, 10 tuple), then the fields: a string writes
its length and its bytes; an enum its owner and its variant; a set its member count, then each
member in the order of the slice (`values.iter()`, sorted); a map its pair count, then key and
value of each pair in key order (`iter()` = `keys().zip(values())`); a record its owner, its
field count and its fields; a list and a tuple their count and items; a message its owner, the
length and bytes of its constructor name, its field count and its fields. Three parts are
abstract (`Leaves`): `write_varint`, the bytes of an `i64` after tag 0 (zigzag, then
`write_varint`), and the bytes of a function. Both sides call the same functions for them, so
theorems 1, 2, 3 and 5 assume nothing of them. Theorem 4 assumes that `encodeState E` is
injective on well-formed states (hypothesis `henc`). It is not proved here. By reading it holds
for the Rust code: each tag is distinct, each count and length is written before its items,
LEB128 (`write_varint`) and zigzag are injective and prefix-free, so the bytes are a prefix-free
code of the value.

## Rust function, line range, Lean definition

Line ranges are from the original review except where the current test reference is named.

| Rust reference implementation                         | lines     | Lean                         |
|-------------------------------------------------------|-----------|------------------------------|
| `encode.rs` `image`                                   | 12-17     | `Perm` (applied: `r o x`)    |
| `encode.rs` `rank`                                    | 20-34     | `Val.rank`                   |
| `encode.rs` `moves`                                   | 37-50     | `moves`                      |
| `encode.rs` `cmp_permuted`                            | 55-88     | `cmpPermuted`                |
| `encode.rs` `lexicographic`                           | 90-99     | `lexBy`                      |
| `encode.rs` `cmp_items`                               | 101-109   | `lexBy (cmpPermuted r)`      |
| `encode.rs` `members`                                 | 112-118   | `members`                    |
| `encode.rs` `pairs`                                   | 121-130   | `pairs`                      |
| `encode.rs` `encode_permuted`                         | 134-184   | `encodePermuted`             |
| `encode.rs` `encode_items`                            | 186-191   | written in `encodePermuted`  |
| `symmetry.rs` `canonical_reference` (test only)       | 279-305   | `canonicalFrom`, `canonLoop` |
| `symmetry.rs` `canonical` (test only; production path) | 244-247  | no direct model              |
| Earlier `symmetry.rs` `permute_value`                 | historical | `permute`                   |
| `symmetry.rs` `permute_state`                         | 140-151   | `permuteState`               |
| `encoding.rs` `EncodedState::encode`                  | 4-15      | `encodeState`                |
| `encoding.rs` `encode_value`                          | 233-300   | `encode`                     |
| `encoding.rs` `Ord for EncodedState` (bytes)          | 193-197   | `lexBy cmpNat`               |
| `state.rs` `#[derive(Ord)] Value`                     | 11-24     | `cmpV`                       |
| `value_set.rs` `ValueSet::new` (`collect_set`)        | 147-152   | `setNew`                     |
| `value_map.rs` `ValueMap::new` (`collect_map`)        | 183-205   | `mapNew`, `dedupKeyLast`     |
| `value_map.rs` `Ord for ValueMap`                     | 216-220   | `lexBy (cmpPair cmpV)`       |
| `value_arena.rs` `Ord for ArenaSlice`                 | 404-412   | `lexBy`                      |

## Where the Lean definition is not a line-by-line copy

1. Integers: `i64` is `Int`; `usize`, `u64` and `u8` are `Nat`. The casts `as u64` of a length
   or a `SymbolId` lose nothing on a 64-bit target. `image` returns `usize`; `Perm` is any
   function `Nat → Nat → Nat`, so the `BTreeMap` lookup with `unwrap_or(variant)` is abstract.
2. Output: `output: &mut Vec<u8>` and its appends are a returned `List Nat`. The scratch buffer of
   `canonical_from` and its `std::mem::replace` are the value `best : Option (List Nat)`.
3. `lexicographic` runs an index loop with `find`; `lexBy` is the same order by recursion.
4. `sort_by` (stable) and `sort_unstable` are both `sortBy`, an insertion sort. Proved:
   `cmpPermuted_total` (a total order on well-formed values, so `sort_by` meets its contract) and
   `members_unique`, `pairs_unique` (every list with the same members that is strictly sorted
   by `cmp_permuted` equals the list of the model). Trusted: a Rust sort returns a permutation
   of its input that is sorted by a total-order comparator. With no two members equal, sorted
   means strictly sorted.
5. The match guard `Value::Set(_) | Value::Map(_) if !moves(value, permutation)` is an
   `if moves .. then .. else encode ..` in each of the two arms.
6. `members` and `pairs` are written in place inside `cmpPermuted` and `encodePermuted` (with
   `List.attach`, for the termination proof); `cmpPermuted_set`, `cmpPermuted_map`,
   `encodePermuted_set`, `encodePermuted_map` prove them equal to the standalone definitions.
7. `ValueMap::new` skips its sort and dedup when the keys are already strictly sorted; `mapNew`
   always runs them; `mapNew_of_strict` proves that they change nothing then.
8. `dedup` compares with `==` (derived `PartialEq`); `setNew` compares with `cmpV a b = .eq`;
   `cmpV_eq` and `cmpV_refl` make the two tests the same.
9. A `ValueMap` holds two slices, keys and values, of equal length; the model holds one list
   of pairs (`iter()` zips the two slices).
10. `FunctionValue` (a named function or a lambda with its captured values) is `func (id : Nat)`
   with the order of `Nat`: its real derived order is not modelled. Neither code renames it.
11. The new `permute_value` (with `permuted`, returning `None` for an unchanged value) is not
   modelled; the key no longer calls it.
12. `WellFormed` (sets strictly sorted, map keys strictly sorted) is a hypothesis. By reading,
   every constructor keeps it: `ValueSet::new` sorts and dedups, `insert`, `remove` and `merge`
   keep the order, `ValueMap::new` sorts and dedups by key, `insert` keeps it; the decoder
   (`from_sorted_slice`, `from_sorted_slices`) only `debug_assert`s it and trusts the byte order
   of an encoding. `permute_wf` proves that a renamed copy is well formed, so a decoded key is.
13. The group: `G` is a list of `Perm` with the identity at `idx`. `from_job` (`symmetry.rs`
   10-69) builds the product of all arrangements of each symmetric set; the sets are disjoint
   (`check/symmetry.rs` 191-195), so each member is a bijection, the identity is a member, and
   the members are closed under composition and inverse. This is read, not proved.
-/

set_option linter.unusedSimpArgs false

namespace Talia.CanonicalKey

/-! ## 1. Orders on numbers, and `Ordering.then` -/

/-- The derived `Ord` of `usize`, `u64` and `u8` (`SymbolId`, a variant index, a byte). -/
def cmpNat (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- The derived `Ord` of `i64`. -/
def cmpInt (a b : Int) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- The derived `Ord` of `bool`: `false < true`. -/
def cmpBool : Bool → Bool → Ordering
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

/-- A total order, as a comparison function: what Rust asks of an `Ord`. -/
structure Lawful {α : Type} (c : α → α → Ordering) : Prop where
  refl : ∀ a, c a a = .eq
  eq : ∀ a b, c a b = .eq → a = b
  swap : ∀ a b, c b a = (c a b).swap
  trans : ∀ a b d, c a b = .lt → c b d = .lt → c a d = .lt

theorem cmpNat_of_lt {a b : Nat} (h : a < b) : cmpNat a b = .lt := by simp [cmpNat, h]
theorem cmpNat_of_eq {a b : Nat} (h : a = b) : cmpNat a b = .eq := by subst h; simp [cmpNat]
theorem cmpNat_of_gt {a b : Nat} (h : b < a) : cmpNat a b = .gt := by
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [cmpNat, h1, h2]

theorem cmpNat_lt_iff {a b : Nat} : cmpNat a b = .lt ↔ a < b := by
  constructor
  · intro H
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact h
    · rw [cmpNat_of_eq h] at H; cases H
    · rw [cmpNat_of_gt h] at H; cases H
  · exact cmpNat_of_lt

theorem cmpNat_lawful : Lawful cmpNat where
  refl _ := cmpNat_of_eq rfl
  eq a b H := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [cmpNat_of_lt h] at H; cases H
    · exact h
    · rw [cmpNat_of_gt h] at H; cases H
  swap a b := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [cmpNat_of_lt h, cmpNat_of_gt h]; rfl
    · rw [cmpNat_of_eq h, cmpNat_of_eq h.symm]; rfl
    · rw [cmpNat_of_gt h, cmpNat_of_lt h]; rfl
  trans _ _ _ h1 h2 := cmpNat_lt_iff.2 (Nat.lt_trans (cmpNat_lt_iff.1 h1) (cmpNat_lt_iff.1 h2))

theorem cmpInt_of_lt {a b : Int} (h : a < b) : cmpInt a b = .lt := by simp [cmpInt, h]
theorem cmpInt_of_eq {a b : Int} (h : a = b) : cmpInt a b = .eq := by subst h; simp [cmpInt]
theorem cmpInt_of_gt {a b : Int} (h : b < a) : cmpInt a b = .gt := by
  have h1 : ¬ a < b := by omega
  have h2 : a ≠ b := by omega
  simp [cmpInt, h1, h2]

theorem cmpInt_lt_iff {a b : Int} : cmpInt a b = .lt ↔ a < b := by
  constructor
  · intro H
    rcases Int.lt_trichotomy a b with h | h | h
    · exact h
    · rw [cmpInt_of_eq h] at H; cases H
    · rw [cmpInt_of_gt h] at H; cases H
  · exact cmpInt_of_lt

theorem cmpInt_lawful : Lawful cmpInt where
  refl _ := cmpInt_of_eq rfl
  eq a b H := by
    rcases Int.lt_trichotomy a b with h | h | h
    · rw [cmpInt_of_lt h] at H; cases H
    · exact h
    · rw [cmpInt_of_gt h] at H; cases H
  swap a b := by
    rcases Int.lt_trichotomy a b with h | h | h
    · rw [cmpInt_of_lt h, cmpInt_of_gt h]; rfl
    · rw [cmpInt_of_eq h, cmpInt_of_eq h.symm]; rfl
    · rw [cmpInt_of_gt h, cmpInt_of_lt h]; rfl
  trans _ _ _ h1 h2 := cmpInt_lt_iff.2 (Int.lt_trans (cmpInt_lt_iff.1 h1) (cmpInt_lt_iff.1 h2))

theorem cmpBool_lawful : Lawful cmpBool where
  refl a := by cases a <;> rfl
  eq a b := by cases a <;> cases b <;> decide
  swap a b := by cases a <;> cases b <;> rfl
  trans a b d := by cases a <;> cases b <;> cases d <;> decide

theorem then_ne {o : Ordering} (p : Ordering) (h : o ≠ .eq) : o.then p = o := by
  cases o <;> first | rfl | exact absurd rfl h

theorem then_swap (o p : Ordering) : o.swap.then p.swap = (o.then p).swap := by
  cases o <;> rfl

theorem then_assoc (o p s : Ordering) : (o.then p).then s = o.then (p.then s) := by
  cases o <;> rfl

theorem then_eq_iff (o p : Ordering) : o.then p = .eq ↔ o = .eq ∧ p = .eq := by
  cases o <;> cases p <;> decide

theorem then_lt_iff (o p : Ordering) : o.then p = .lt ↔ o = .lt ∨ (o = .eq ∧ p = .lt) := by
  cases o <;> cases p <;> decide

theorem lt_of_ne_ne {o : Ordering} (h1 : o ≠ .gt) (h2 : o ≠ .eq) : o = .lt := by
  cases o <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- `(c a b).then p` is transitive when `c` is, on the three items at hand. -/
theorem then_trans {α : Type} {c : α → α → Ordering} {a b d : α} {p q s : Ordering}
    (heq1 : c a b = .eq → a = b) (heq2 : c b d = .eq → b = d)
    (htr : c a b = .lt → c b d = .lt → c a d = .lt)
    (hs : p = .lt → q = .lt → s = .lt)
    (hp : (c a b).then p = .lt) (hq : (c b d).then q = .lt) : (c a d).then s = .lt := by
  rw [then_lt_iff] at hp hq ⊢
  rcases hp with hp | ⟨e1, hp⟩ <;> rcases hq with hq | ⟨e2, hq⟩
  · exact Or.inl (htr hp hq)
  · rw [← heq2 e2]; exact Or.inl hp
  · rw [heq1 e1]; exact Or.inl hq
  · refine Or.inr ⟨?_, hs hp hq⟩
    rw [← heq2 e2]; exact e1

namespace Lawful

variable {α : Type} {c : α → α → Ordering}

theorem le_of_not_lt (L : Lawful c) {a b : α} (h : c a b ≠ .lt) : c b a ≠ .gt := by
  rw [L.swap a b]
  cases e : c a b <;> first | decide | exact absurd e h

theorem le_trans (L : Lawful c) {a b d : α} (h1 : c a b ≠ .gt) (h2 : c b d ≠ .gt) :
    c a d ≠ .gt := by
  cases e1 : c a b with
  | gt => exact absurd e1 h1
  | eq => rw [L.eq a b e1]; exact h2
  | lt =>
    cases e2 : c b d with
    | gt => exact absurd e2 h2
    | eq => rw [← L.eq b d e2, e1]; decide
    | lt => rw [L.trans a b d e1 e2]; decide

theorem lt_of_lt_le (L : Lawful c) {a b d : α} (h1 : c a b = .lt) (h2 : c b d ≠ .gt) :
    c a d = .lt := by
  cases e2 : c b d with
  | gt => exact absurd e2 h2
  | eq => rw [← L.eq b d e2]; exact h1
  | lt => exact L.trans a b d h1 e2

theorem asymm (L : Lawful c) {a b : α} (h : c a b = .lt) : c b a ≠ .lt := by
  rw [L.swap a b, h]; decide

end Lawful

/-! ## 2. Lists: the lexicographic order, insertion sort, `dedup`, concatenation -/

theorem mem_head {α : Type} {a : α} {l : List α} : a ∈ a :: l := by simp
theorem mem_tail {α : Type} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l := by simp [h]

/-- The order of a Rust slice (`[T]: Ord`) and of `lexicographic` (`encode.rs` 90-99): the first
pair of items that differ decides; when one list is a prefix of the other, the shorter is less. -/
def lexBy {α β : Type} (c : α → β → Ordering) : List α → List β → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (c x y).then (lexBy c xs ys)

theorem lexBy_map {α β γ δ : Type} (c : α → β → Ordering) (f : γ → α) (g : δ → β) :
    ∀ (xs : List γ) (ys : List δ),
      lexBy (fun x y => c (f x) (g y)) xs ys = lexBy c (xs.map f) (ys.map g)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [lexBy, List.map_cons]
    rw [lexBy_map c f g xs ys]

theorem lexBy_attach {α β : Type} (c : α → β → Ordering) (l : List α) (m : List β) :
    lexBy (fun x y => c x.1 y.1) l.attach m.attach = lexBy c l m := by
  rw [lexBy_map c Subtype.val Subtype.val, List.attach_map_subtype_val,
    List.attach_map_subtype_val]

theorem lexBy_congr {α β : Type} {c d : α → β → Ordering} :
    ∀ (xs : List α) (ys : List β), (∀ x ∈ xs, ∀ y ∈ ys, c x y = d x y) →
      lexBy c xs ys = lexBy d xs ys
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [lexBy]
    rw [h x mem_head y mem_head,
      lexBy_congr xs ys (fun a ha b hb => h a (mem_tail ha) b (mem_tail hb))]

theorem lexBy_refl {α : Type} {c : α → α → Ordering} :
    ∀ xs : List α, (∀ x ∈ xs, c x x = .eq) → lexBy c xs xs = .eq
  | [], _ => rfl
  | x :: xs, h => by
    simp only [lexBy]
    rw [h x mem_head, lexBy_refl xs (fun a ha => h a (mem_tail ha))]
    rfl

theorem lexBy_eq {α : Type} {c : α → α → Ordering} :
    ∀ xs ys : List α, (∀ x ∈ xs, ∀ y ∈ ys, c x y = .eq → x = y) →
      lexBy c xs ys = .eq → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [lexBy] at h
  | _ :: _, [], _, h => by simp [lexBy] at h
  | x :: xs, y :: ys, hc, h => by
    simp only [lexBy] at h
    rw [then_eq_iff] at h
    rw [hc x mem_head y mem_head h.1,
      lexBy_eq xs ys (fun a ha b hb => hc a (mem_tail ha) b (mem_tail hb)) h.2]

theorem lexBy_swap {α : Type} {c : α → α → Ordering} :
    ∀ xs ys : List α, (∀ x ∈ xs, ∀ y ∈ ys, c y x = (c x y).swap) →
      lexBy c ys xs = (lexBy c xs ys).swap
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [lexBy]
    rw [h x mem_head y mem_head,
      lexBy_swap xs ys (fun a ha b hb => h a (mem_tail ha) b (mem_tail hb)), then_swap]

theorem lexBy_trans {α : Type} {c : α → α → Ordering} :
    ∀ xs ys zs : List α,
      (∀ x ∈ xs, c x x = .eq) →
      (∀ x ∈ xs, ∀ y ∈ ys, c x y = .eq → x = y) →
      (∀ y ∈ ys, ∀ z ∈ zs, c y z = .eq → y = z) →
      (∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, c x y = .lt → c y z = .lt → c x z = .lt) →
      lexBy c xs ys = .lt → lexBy c ys zs = .lt → lexBy c xs zs = .lt
  | [], [], _, _, _, _, _, h1, _ => by simp [lexBy] at h1
  | [], _ :: _, [], _, _, _, _, _, h2 => by simp [lexBy] at h2
  | [], _ :: _, _ :: _, _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _, h1, _ => by simp [lexBy] at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, h2 => by simp [lexBy] at h2
  | x :: xs, y :: ys, z :: zs, hr, he1, he2, ht, h1, h2 => by
    simp only [lexBy] at h1 h2 ⊢
    rw [then_lt_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (ht x mem_head y mem_head z mem_head h1 h2)
    · rw [← he2 y mem_head z mem_head e2]; exact Or.inl h1
    · rw [he1 x mem_head y mem_head e1]; exact Or.inl h2
    · have hxy := he1 x mem_head y mem_head e1
      have hyz := he2 y mem_head z mem_head e2
      refine Or.inr ⟨?_, lexBy_trans xs ys zs (fun a ha => hr a (mem_tail ha))
        (fun a ha b hb => he1 a (mem_tail ha) b (mem_tail hb))
        (fun a ha b hb => he2 a (mem_tail ha) b (mem_tail hb))
        (fun a ha b hb d hd => ht a (mem_tail ha) b (mem_tail hb) d (mem_tail hd)) h1 h2⟩
      rw [← hyz, ← hxy]; exact hr x mem_head

theorem lexBy_lawful {α : Type} {c : α → α → Ordering} (L : Lawful c) : Lawful (lexBy c) where
  refl xs := lexBy_refl xs (fun x _ => L.refl x)
  eq xs ys := lexBy_eq xs ys (fun x _ y _ => L.eq x y)
  swap xs ys := lexBy_swap xs ys (fun x _ y _ => L.swap x y)
  trans xs ys zs := lexBy_trans xs ys zs (fun x _ => L.refl x) (fun x _ y _ => L.eq x y)
    (fun x _ y _ => L.eq x y) (fun x _ y _ z _ => L.trans x y z)

/-- The order of a pair `(key, value)`: the key, then the value (the tuple `Ord` that
`ValueMap::cmp`, `value_map.rs` 216-220, uses through `iter().cmp`). -/
def cmpPair {α : Type} (c : α → α → Ordering) (p q : α × α) : Ordering :=
  (c p.1 q.1).then (c p.2 q.2)

theorem cmpPair_refl {α : Type} {c : α → α → Ordering} {p : α × α}
    (h1 : c p.1 p.1 = .eq) (h2 : c p.2 p.2 = .eq) : cmpPair c p p = .eq := by
  unfold cmpPair; rw [h1, h2]; rfl

theorem cmpPair_eq {α : Type} {c : α → α → Ordering} {p q : α × α}
    (h1 : c p.1 q.1 = .eq → p.1 = q.1) (h2 : c p.2 q.2 = .eq → p.2 = q.2)
    (h : cmpPair c p q = .eq) : p = q := by
  unfold cmpPair at h; rw [then_eq_iff] at h
  exact Prod.ext (h1 h.1) (h2 h.2)

theorem cmpPair_swap {α : Type} {c : α → α → Ordering} {p q : α × α}
    (h1 : c q.1 p.1 = (c p.1 q.1).swap) (h2 : c q.2 p.2 = (c p.2 q.2).swap) :
    cmpPair c q p = (cmpPair c p q).swap := by
  unfold cmpPair; rw [h1, h2, then_swap]

/-- Insertion into a sorted list: before the first item that is not less. -/
def insertBy {α : Type} (c : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if c x y = .gt then y :: insertBy c x ys else x :: y :: ys

/-- The model of Rust's `sort_by` and `sort_unstable`: a stable insertion sort. With a total order
and no two items that compare equal, every sort gives this list (`sorted_unique`). -/
def sortBy {α : Type} (c : α → α → Ordering) : List α → List α
  | [] => []
  | x :: xs => insertBy c x (sortBy c xs)

theorem mem_insertBy {α : Type} {c : α → α → Ordering} {x a : α} :
    ∀ ys : List α, a ∈ insertBy c x ys ↔ a = x ∨ a ∈ ys
  | [] => by simp [insertBy]
  | y :: ys => by
    simp only [insertBy]
    split
    · simp only [List.mem_cons, mem_insertBy ys]
      exact or_left_comm
    · exact List.mem_cons

theorem mem_sortBy {α : Type} {c : α → α → Ordering} {a : α} :
    ∀ xs : List α, a ∈ sortBy c xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: xs => by
    simp only [sortBy]
    rw [mem_insertBy, mem_sortBy xs, List.mem_cons]

theorem length_insertBy {α : Type} {c : α → α → Ordering} {x : α} :
    ∀ ys : List α, (insertBy c x ys).length = ys.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertBy]
    split
    · simp only [List.length_cons, length_insertBy ys]
    · rfl

theorem length_sortBy {α : Type} {c : α → α → Ordering} :
    ∀ xs : List α, (sortBy c xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [sortBy, length_insertBy, length_sortBy xs, List.length_cons]

theorem insertBy_map {α β : Type} (c : β → β → Ordering) (f : α → β) (x : α) :
    ∀ ys : List α,
      (insertBy (fun a b => c (f a) (f b)) x ys).map f = insertBy c (f x) (ys.map f)
  | [] => rfl
  | y :: ys => by
    simp only [insertBy, List.map_cons]
    by_cases h : c (f x) (f y) = .gt
    · rw [if_pos h, if_pos h, List.map_cons, insertBy_map c f x ys]
    · rw [if_neg h, if_neg h]
      simp only [List.map_cons]

theorem sortBy_map {α β : Type} (c : β → β → Ordering) (f : α → β) :
    ∀ xs : List α, (sortBy (fun a b => c (f a) (f b)) xs).map f = sortBy c (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [sortBy, List.map_cons]
    rw [insertBy_map, sortBy_map c f xs]

theorem insertBy_congr {α : Type} {c d : α → α → Ordering} {x : α} :
    ∀ ys : List α, (∀ y ∈ ys, c x y = d x y) → insertBy c x ys = insertBy d x ys
  | [], _ => rfl
  | y :: ys, h => by
    simp only [insertBy]
    rw [h y mem_head, insertBy_congr ys (fun z hz => h z (mem_tail hz))]

theorem sortBy_congr {α : Type} {c d : α → α → Ordering} :
    ∀ xs : List α, (∀ a ∈ xs, ∀ b ∈ xs, c a b = d a b) → sortBy c xs = sortBy d xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [sortBy]
    rw [sortBy_congr xs (fun a ha b hb => h a (mem_tail ha) b (mem_tail hb))]
    exact insertBy_congr _ (fun y hy => h x mem_head y (mem_tail ((mem_sortBy xs).1 hy)))

theorem sortBy_of_sorted {α : Type} {c : α → α → Ordering} :
    ∀ xs : List α, xs.Pairwise (fun a b => c a b = .lt) → sortBy c xs = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [sortBy]
    rw [sortBy_of_sorted xs h.2]
    cases xs with
    | nil => rfl
    | cons y ys => simp [insertBy, h.1 y mem_head]

theorem pairwise_imp_mem {α : Type} {R S : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → (∀ a ∈ l, ∀ b ∈ l, R a b → S a b) → l.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | x :: xs, h, H => by
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => H x mem_head b (mem_tail hb) (h.1 b hb),
      pairwise_imp_mem h.2 (fun a ha b hb => H a (mem_tail ha) b (mem_tail hb))⟩

theorem pairwise_insertBy {α : Type} {c : α → α → Ordering} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) {x : α} :
    ∀ ys : List α, (∀ y ∈ ys, R x y) → ys.Pairwise R → (insertBy c x ys).Pairwise R
  | [], _, _ => by simp [insertBy]
  | y :: ys, hx, hy => by
    rw [List.pairwise_cons] at hy
    simp only [insertBy]
    split
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, pairwise_insertBy hR ys (fun z hz => hx z (mem_tail hz)) hy.2⟩
      rcases (mem_insertBy ys).1 hz with h | h
      · rw [h]; exact hR x y (hx y mem_head)
      · exact hy.1 z h
    · rw [List.pairwise_cons]
      exact ⟨hx, List.pairwise_cons.2 hy⟩

theorem pairwise_sortBy {α : Type} {c : α → α → Ordering} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) : ∀ xs : List α, xs.Pairwise R → (sortBy c xs).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [sortBy]
    exact pairwise_insertBy hR _ (fun y hy => h.1 y ((mem_sortBy xs).1 hy))
      (pairwise_sortBy hR xs h.2)

theorem sorted_insertBy {α : Type} {c : α → α → Ordering}
    (hsw : ∀ a b, c b a = (c a b).swap)
    (hle : ∀ a b d, c a b ≠ .gt → c b d ≠ .gt → c a d ≠ .gt) {x : α} :
    ∀ ys : List α, ys.Pairwise (fun a b => c a b ≠ .gt) →
      (insertBy c x ys).Pairwise (fun a b => c a b ≠ .gt)
  | [], _ => by simp [insertBy]
  | y :: ys, hy => by
    rw [List.pairwise_cons] at hy
    simp only [insertBy]
    split
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, sorted_insertBy hsw hle ys hy.2⟩
      rcases (mem_insertBy ys).1 hz with h | h
      · rw [h, hsw x y, hxy]; decide
      · exact hy.1 z h
    · rename_i hxy
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.2 hy⟩
      rcases List.mem_cons.1 hz with h | h
      · rw [h]; exact hxy
      · exact hle x y z hxy (hy.1 z h)

theorem sorted_sortBy {α : Type} {c : α → α → Ordering}
    (hsw : ∀ a b, c b a = (c a b).swap)
    (hle : ∀ a b d, c a b ≠ .gt → c b d ≠ .gt → c a d ≠ .gt) :
    ∀ xs : List α, (sortBy c xs).Pairwise (fun a b => c a b ≠ .gt)
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [sortBy]
    exact sorted_insertBy hsw hle _ (sorted_sortBy hsw hle xs)

theorem pairwise_lt_of {α : Type} {c : α → α → Ordering} :
    ∀ xs : List α, xs.Pairwise (fun a b => c a b ≠ .gt) →
      xs.Pairwise (fun a b => c a b ≠ .eq) → xs.Pairwise (fun a b => c a b = .lt)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, h1, h2 => by
    rw [List.pairwise_cons] at h1 h2 ⊢
    exact ⟨fun y hy => lt_of_ne_ne (h1.1 y hy) (h2.1 y hy), pairwise_lt_of xs h1.2 h2.2⟩

/-- Two lists that are strictly sorted by an asymmetric relation and have the same members are
equal. So every correct sort of a list with no ties gives one result. -/
theorem sorted_unique {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → ¬ R b a) :
    ∀ xs ys : List α, xs.Pairwise R → ys.Pairwise R → (∀ a, a ∈ xs ↔ a ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 mem_head) (by simp)
  | x :: _, [], _, _, h => absurd ((h x).1 mem_head) (by simp)
  | x :: xs, y :: ys, hx, hy, h => by
    rw [List.pairwise_cons] at hx hy
    have hxy : x = y := by
      rcases List.mem_cons.1 ((h x).1 mem_head) with e | e
      · exact e
      · rcases List.mem_cons.1 ((h y).2 mem_head) with e' | e'
        · exact e'.symm
        · exact absurd (hy.1 x e) (hR x y (hx.1 y e'))
    have tails : ∀ a, a ∈ xs ↔ a ∈ ys := by
      intro a
      constructor
      · intro ha
        rcases List.mem_cons.1 ((h a).1 (mem_tail ha)) with e | e
        · rw [e, ← hxy] at ha
          exact absurd (hx.1 x ha) (fun r => hR x x r r)
        · exact e
      · intro ha
        rcases List.mem_cons.1 ((h a).2 (mem_tail ha)) with e | e
        · rw [e, hxy] at ha
          exact absurd (hy.1 y ha) (fun r => hR y y r r)
        · exact e
    rw [hxy, sorted_unique hR xs ys hx.2 hy.2 tails]

/-- Rust's `Vec::dedup_by`: an item equal to the item kept before it is removed. -/
def dedupBy {α : Type} (e : α → α → Bool) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: ys => if e x y then dedupBy e (x :: ys) else x :: dedupBy e (y :: ys)
termination_by l => l.length

theorem dedupBy_of_pairwise {α : Type} {e : α → α → Bool} :
    ∀ xs : List α, xs.Pairwise (fun a b => e a b = false) → dedupBy e xs = xs
  | [], _ => by rw [dedupBy]
  | [x], _ => by rw [dedupBy]
  | x :: y :: ys, h => by
    rw [List.pairwise_cons] at h
    have hxy : ¬ (e x y = true) := by rw [h.1 y mem_head]; decide
    rw [dedupBy, if_neg hxy, dedupBy_of_pairwise (y :: ys) h.2]

theorem mem_dedupBy {α : Type} {e : α → α → Bool} (he : ∀ a b, e a b = true → a = b) (a : α) :
    ∀ xs : List α, a ∈ dedupBy e xs ↔ a ∈ xs
  | [] => by rw [dedupBy]
  | [x] => by rw [dedupBy]
  | x :: y :: ys => by
    rw [dedupBy]
    split
    · rename_i h
      have hxy := he x y h
      rw [mem_dedupBy he a (x :: ys), hxy]
      simp
    · rw [List.mem_cons, mem_dedupBy he a (y :: ys), ← List.mem_cons]
termination_by xs => xs.length

theorem strict_dedupBy {α : Type} {c : α → α → Ordering} (L : Lawful c) :
    ∀ xs : List α, xs.Pairwise (fun a b => c a b ≠ .gt) →
      (dedupBy (fun a b => decide (c a b = .eq)) xs).Pairwise (fun a b => c a b = .lt)
  | [], _ => by rw [dedupBy]; exact List.Pairwise.nil
  | [x], _ => by rw [dedupBy]; simp
  | x :: y :: ys, h => by
    have h' := List.pairwise_cons.1 h
    have h'' := List.pairwise_cons.1 h'.2
    rw [dedupBy]
    split
    · exact strict_dedupBy L (x :: ys)
        (List.pairwise_cons.2 ⟨fun z hz => h'.1 z (mem_tail hz), h''.2⟩)
    · rename_i hxy
      have hne : c x y ≠ .eq := fun he => hxy (decide_eq_true he)
      have hlt : c x y = .lt := lt_of_ne_ne (h'.1 y mem_head) hne
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, strict_dedupBy L (y :: ys) h'.2⟩
      have hz' := (mem_dedupBy (fun a b hab => L.eq a b (of_decide_eq_true hab)) z (y :: ys)).1 hz
      rcases List.mem_cons.1 hz' with e | e
      · rw [e]; exact hlt
      · exact L.lt_of_lt_le hlt (h''.1 z e)
termination_by xs => xs.length

/-- Rust's `ValueMap::new` dedup (`value_map.rs` 190-197): of two pairs with equal keys, the key
of the first and the value of the last are kept. -/
def dedupKeyLast {α β : Type} (c : α → α → Ordering) : List (α × β) → List (α × β)
  | [] => []
  | [p] => [p]
  | p :: q :: qs =>
    if c p.1 q.1 = .eq then dedupKeyLast c ((p.1, q.2) :: qs) else p :: dedupKeyLast c (q :: qs)
termination_by l => l.length

theorem dedupKeyLast_of_pairwise {α β : Type} {c : α → α → Ordering} :
    ∀ ps : List (α × β), ps.Pairwise (fun p q => c p.1 q.1 ≠ .eq) → dedupKeyLast c ps = ps
  | [], _ => by rw [dedupKeyLast]
  | [p], _ => by rw [dedupKeyLast]
  | p :: q :: qs, h => by
    rw [List.pairwise_cons] at h
    rw [dedupKeyLast, if_neg (h.1 q mem_head), dedupKeyLast_of_pairwise (q :: qs) h.2]

/-- The bytes that a loop of `output.extend` writes: each item's bytes in turn. -/
def catMap {α : Type} (f : α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => f x ++ catMap f xs

theorem catMap_map {α β : Type} (f : β → List Nat) (g : α → β) :
    ∀ xs : List α, catMap (fun x => f (g x)) xs = catMap f (xs.map g)
  | [] => rfl
  | x :: xs => by simp only [catMap, List.map_cons, catMap_map f g xs]

theorem catMap_attach {α : Type} (f : α → List Nat) (l : List α) :
    catMap (fun x => f x.1) l.attach = catMap f l := by
  rw [catMap_map f Subtype.val, List.attach_map_subtype_val]

theorem catMap_congr {α : Type} {f g : α → List Nat} :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → catMap f xs = catMap g xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [catMap]
    rw [h x mem_head, catMap_congr xs (fun a ha => h a (mem_tail ha))]

theorem map_attach' {α β : Type} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by simp

theorem any_attach' {α : Type} (l : List α) (p : α → Bool) :
    (l.attach.any fun x => p x.1) = l.any p := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨x, _, hx⟩; exact ⟨x.1, x.2, hx⟩
  · rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx⟩, List.mem_attach _ _, h⟩

theorem map_eq_self {α : Type} {f : α → α} : ∀ l : List α, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x mem_head, map_eq_self xs (fun a ha => h a (mem_tail ha))]

theorem attachSort_val {α : Type} (c : α → α → Ordering) (b : Bool) (l : List α) :
    (if b then sortBy (fun x y => c x.1 y.1) l.attach else l.attach).map Subtype.val =
      if b then sortBy c l else l := by
  by_cases h : b = true
  · rw [if_pos h, if_pos h, sortBy_map c Subtype.val, List.attach_map_subtype_val]
  · rw [if_neg h, if_neg h, List.attach_map_subtype_val]

/-! ## 3. The value type and its order (the derived `Ord` of `Value`, `state.rs` 11-24) -/

/-- `Value<'a>` of `src/explore/state.rs` 12-24. The table in the header gives each variant. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (bytes : List Nat)
  | enum (owner variant : Nat)
  | record (owner : Nat) (fields : List Val)
  | message (owner : Nat) (ctor : List Nat) (fields : List Val)
  | tuple (items : List Val)
  | set (members : List Val)
  | list (items : List Val)
  | map (pairs : List (Val × Val))
  | func (id : Nat)

/-- The position of the variant in the declaration of `Value` (`rank`, `encode.rs` 20-34). -/
def Val.rank : Val → Nat
  | .int _ => 0
  | .bool _ => 1
  | .str _ => 2
  | .enum _ _ => 3
  | .record _ _ => 4
  | .message _ _ _ => 5
  | .tuple _ => 6
  | .set _ => 7
  | .list _ => 8
  | .map _ => 9
  | .func _ => 10

theorem size_record {x : Val} {o : Nat} {fs : List Val} (h : x ∈ fs) :
    sizeOf x < sizeOf (Val.record o fs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Val.record.sizeOf_spec]; omega
theorem size_message {x : Val} {o : Nat} {c : List Nat} {fs : List Val} (h : x ∈ fs) :
    sizeOf x < sizeOf (Val.message o c fs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Val.message.sizeOf_spec]; omega
theorem size_tuple {x : Val} {fs : List Val} (h : x ∈ fs) : sizeOf x < sizeOf (Val.tuple fs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Val.tuple.sizeOf_spec]; omega
theorem size_set {x : Val} {fs : List Val} (h : x ∈ fs) : sizeOf x < sizeOf (Val.set fs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Val.set.sizeOf_spec]; omega
theorem size_list {x : Val} {fs : List Val} (h : x ∈ fs) : sizeOf x < sizeOf (Val.list fs) := by
  have := List.sizeOf_lt_of_mem h; simp only [Val.list.sizeOf_spec]; omega
theorem size_map_fst {p : Val × Val} {ps : List (Val × Val)} (h : p ∈ ps) :
    sizeOf p.1 < sizeOf (Val.map ps) := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨k, v⟩ := p
  simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *; omega
theorem size_map_snd {p : Val × Val} {ps : List (Val × Val)} (h : p ∈ ps) :
    sizeOf p.2 < sizeOf (Val.map ps) := by
  have := List.sizeOf_lt_of_mem h
  obtain ⟨k, v⟩ := p
  simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *; omega

/-- Strong induction on the size of a value. -/
theorem sizeInd {P : Val → Prop} (h : ∀ a, (∀ b, sizeOf b < sizeOf a → P b) → P a) :
    ∀ a, P a := by
  suffices H : ∀ n, ∀ a : Val, sizeOf a < n → P a from fun a => H _ a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero _)
  | succ n ih => intro a ha; exact h a (fun b hb => ih b (by omega))

/-- Strong induction on two values at once: the parts of either value are smaller. -/
theorem sizeInd2 {P : Val → Val → Prop}
    (h : ∀ a b, (∀ x y, sizeOf x < max (sizeOf a) (sizeOf b) →
      sizeOf y < max (sizeOf a) (sizeOf b) → P x y) → P a b) : ∀ a b, P a b := by
  suffices H : ∀ n, ∀ a b : Val, sizeOf a < n → sizeOf b < n → P a b from
    fun a b => H _ a b (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.lt_succ_of_le (Nat.le_max_right _ _))
  intro n
  induction n with
  | zero => intro a b ha; exact absurd ha (Nat.not_lt_zero _)
  | succ n ih =>
    intro a b ha hb
    exact h a b (fun x y hx hy => ih x y (by omega) (by omega))

/-- The derived `Ord` of `Value` (`#[derive(Ord)]`, `mod.rs` 65): two values of one variant compare
their fields in order; two values of two variants compare the position of the variant.
`ArenaSlice` compares as its slice (`value_arena.rs` 404-412: the pointer test only shortens an
equal case), `ArenaString` as its bytes, `ValueSet` as its sorted slice (`value_set.rs` 4),
`ValueMap` as its pairs in order (`value_map.rs` 216-220). -/
def cmpV (a b : Val) : Ordering :=
  match a, b with
  | .int x, .int y => cmpInt x y
  | .bool x, .bool y => cmpBool x y
  | .str x, .str y => lexBy cmpNat x y
  | .enum o v, .enum o' v' => (cmpNat o o').then (cmpNat v v')
  | .record o fs, .record o' gs =>
    (cmpNat o o').then (lexBy (fun x y => cmpV x.1 y.1) fs.attach gs.attach)
  | .message o c fs, .message o' c' gs =>
    (cmpNat o o').then ((lexBy cmpNat c c').then
      (lexBy (fun x y => cmpV x.1 y.1) fs.attach gs.attach))
  | .tuple fs, .tuple gs => lexBy (fun x y => cmpV x.1 y.1) fs.attach gs.attach
  | .set fs, .set gs => lexBy (fun x y => cmpV x.1 y.1) fs.attach gs.attach
  | .list fs, .list gs => lexBy (fun x y => cmpV x.1 y.1) fs.attach gs.attach
  | .map ps, .map qs =>
    lexBy (fun p q => (cmpV p.1.1 q.1.1).then (cmpV p.1.2 q.1.2)) ps.attach qs.attach
  | .func f, .func g => cmpNat f g
  | a, b => cmpNat a.rank b.rank
termination_by max (sizeOf a) (sizeOf b)
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2; have h2 := List.sizeOf_lt_of_mem y.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2; have h2 := List.sizeOf_lt_of_mem q.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p; obtain ⟨⟨k2, v2⟩, _⟩ := q
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

theorem cmpV_int (x y : Int) : cmpV (.int x) (.int y) = cmpInt x y := by rw [cmpV.eq_def]
theorem cmpV_bool (x y : Bool) : cmpV (.bool x) (.bool y) = cmpBool x y := by rw [cmpV.eq_def]
theorem cmpV_str (x y : List Nat) : cmpV (.str x) (.str y) = lexBy cmpNat x y := by
  rw [cmpV.eq_def]
theorem cmpV_enum (o v o' v' : Nat) :
    cmpV (.enum o v) (.enum o' v') = (cmpNat o o').then (cmpNat v v') := by rw [cmpV.eq_def]
theorem cmpV_record (o o' : Nat) (fs gs : List Val) :
    cmpV (.record o fs) (.record o' gs) = (cmpNat o o').then (lexBy cmpV fs gs) := by
  rw [cmpV.eq_def]; exact congrArg (Ordering.then (cmpNat o o')) (lexBy_attach cmpV fs gs)
theorem cmpV_message (o o' : Nat) (c c' : List Nat) (fs gs : List Val) :
    cmpV (.message o c fs) (.message o' c' gs) =
      (cmpNat o o').then ((lexBy cmpNat c c').then (lexBy cmpV fs gs)) := by
  rw [cmpV.eq_def]
  exact congrArg (fun z => (cmpNat o o').then ((lexBy cmpNat c c').then z))
    (lexBy_attach cmpV fs gs)
theorem cmpV_tuple (fs gs : List Val) : cmpV (.tuple fs) (.tuple gs) = lexBy cmpV fs gs := by
  rw [cmpV.eq_def]; exact lexBy_attach cmpV fs gs
theorem cmpV_set (fs gs : List Val) : cmpV (.set fs) (.set gs) = lexBy cmpV fs gs := by
  rw [cmpV.eq_def]; exact lexBy_attach cmpV fs gs
theorem cmpV_list (fs gs : List Val) : cmpV (.list fs) (.list gs) = lexBy cmpV fs gs := by
  rw [cmpV.eq_def]; exact lexBy_attach cmpV fs gs
theorem cmpV_map (ps qs : List (Val × Val)) :
    cmpV (.map ps) (.map qs) = lexBy (cmpPair cmpV) ps qs := by
  rw [cmpV.eq_def]; exact lexBy_attach (cmpPair cmpV) ps qs
theorem cmpV_func (f g : Nat) : cmpV (.func f) (.func g) = cmpNat f g := by rw [cmpV.eq_def]

/-- Two values of two variants compare the position of the variant. -/
theorem cmpV_rank {a b : Val} (h : a.rank ≠ b.rank) : cmpV a b = cmpNat a.rank b.rank := by
  cases a <;> cases b <;> first | exact absurd rfl h | rw [cmpV.eq_def]

theorem cmpV_rank_le {a b : Val} (h : cmpV a b = .lt) : a.rank ≤ b.rank := by
  by_cases hr : a.rank = b.rank
  · omega
  · rw [cmpV_rank hr] at h; have := cmpNat_lt_iff.1 h; omega

theorem cmpV_refl : ∀ a : Val, cmpV a a = .eq := by
  refine sizeInd ?_
  intro a ih
  cases a with
  | int x => rw [cmpV_int]; exact cmpInt_lawful.refl x
  | bool x => rw [cmpV_bool]; exact cmpBool_lawful.refl x
  | str s => rw [cmpV_str]; exact (lexBy_lawful cmpNat_lawful).refl s
  | enum o v => rw [cmpV_enum, cmpNat_lawful.refl, cmpNat_lawful.refl]; rfl
  | record o fs =>
    rw [cmpV_record, cmpNat_lawful.refl]
    exact lexBy_refl fs (fun x hx => ih x (size_record hx))
  | message o c fs =>
    rw [cmpV_message, cmpNat_lawful.refl, (lexBy_lawful cmpNat_lawful).refl]
    exact lexBy_refl fs (fun x hx => ih x (size_message hx))
  | tuple fs => rw [cmpV_tuple]; exact lexBy_refl fs (fun x hx => ih x (size_tuple hx))
  | set fs => rw [cmpV_set]; exact lexBy_refl fs (fun x hx => ih x (size_set hx))
  | list fs => rw [cmpV_list]; exact lexBy_refl fs (fun x hx => ih x (size_list hx))
  | map ps =>
    rw [cmpV_map]
    exact lexBy_refl ps (fun p hp =>
      cmpPair_refl (ih p.1 (size_map_fst hp)) (ih p.2 (size_map_snd hp)))
  | func f => rw [cmpV_func]; exact cmpNat_lawful.refl f

theorem cmpV_eq : ∀ a b : Val, cmpV a b = .eq → a = b := by
  refine sizeInd (P := fun a => ∀ b, cmpV a b = .eq → a = b) ?_
  intro a ih b hab
  by_cases hr : a.rank = b.rank
  · cases a with
    | int x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_int] at hab; rw [cmpInt_lawful.eq _ _ hab]
    | bool x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_bool] at hab; rw [cmpBool_lawful.eq _ _ hab]
    | str s =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_str] at hab; rw [(lexBy_lawful cmpNat_lawful).eq _ _ hab]
    | enum o v =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_enum, then_eq_iff] at hab
      rw [cmpNat_lawful.eq _ _ hab.1, cmpNat_lawful.eq _ _ hab.2]
    | record o fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_record, then_eq_iff] at hab
      rw [cmpNat_lawful.eq _ _ hab.1,
        lexBy_eq _ _ (fun x hx y _ => ih x (size_record hx) y) hab.2]
    | message o c fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_message, then_eq_iff, then_eq_iff] at hab
      rw [cmpNat_lawful.eq _ _ hab.1, (lexBy_lawful cmpNat_lawful).eq _ _ hab.2.1,
        lexBy_eq _ _ (fun x hx y _ => ih x (size_message hx) y) hab.2.2]
    | tuple fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_tuple] at hab
      rw [lexBy_eq _ _ (fun x hx y _ => ih x (size_tuple hx) y) hab]
    | set fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_set] at hab
      rw [lexBy_eq _ _ (fun x hx y _ => ih x (size_set hx) y) hab]
    | list fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_list] at hab
      rw [lexBy_eq _ _ (fun x hx y _ => ih x (size_list hx) y) hab]
    | map ps =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_map] at hab
      rw [lexBy_eq _ _ (fun p hp q _ => cmpPair_eq (ih p.1 (size_map_fst hp) q.1)
        (ih p.2 (size_map_snd hp) q.2)) hab]
    | func f =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_func] at hab; rw [cmpNat_lawful.eq _ _ hab]
  · rw [cmpV_rank hr] at hab; exact absurd (cmpNat_lawful.eq _ _ hab) hr

theorem cmpV_swap : ∀ a b : Val, cmpV b a = (cmpV a b).swap := by
  refine sizeInd (P := fun a => ∀ b, cmpV b a = (cmpV a b).swap) ?_
  intro a ih b
  by_cases hr : a.rank = b.rank
  · cases a with
    | int x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_int, cmpV_int, cmpInt_lawful.swap]
    | bool x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_bool, cmpV_bool, cmpBool_lawful.swap]
    | str s =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_str, cmpV_str, (lexBy_lawful cmpNat_lawful).swap]
    | enum o v =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_enum, cmpV_enum, cmpNat_lawful.swap o, cmpNat_lawful.swap v, then_swap]
    | record o fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i o' gs
      rw [cmpV_record, cmpV_record, cmpNat_lawful.swap o,
        lexBy_swap fs gs (fun x hx y _ => ih x (size_record hx) y), then_swap]
    | message o c fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i o' c' gs
      rw [cmpV_message, cmpV_message, cmpNat_lawful.swap o, (lexBy_lawful cmpNat_lawful).swap c,
        lexBy_swap fs gs (fun x hx y _ => ih x (size_message hx) y), then_swap, then_swap]
    | tuple fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      rw [cmpV_tuple, cmpV_tuple, lexBy_swap fs gs (fun x hx y _ => ih x (size_tuple hx) y)]
    | set fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      rw [cmpV_set, cmpV_set, lexBy_swap fs gs (fun x hx y _ => ih x (size_set hx) y)]
    | list fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      rw [cmpV_list, cmpV_list, lexBy_swap fs gs (fun x hx y _ => ih x (size_list hx) y)]
    | map ps =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i qs
      rw [cmpV_map, cmpV_map, lexBy_swap ps qs (fun p hp q _ =>
        cmpPair_swap (ih p.1 (size_map_fst hp) q.1) (ih p.2 (size_map_snd hp) q.2))]
    | func f =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpV_func, cmpV_func, cmpNat_lawful.swap]
  · rw [cmpV_rank hr, cmpV_rank (Ne.symm hr), cmpNat_lawful.swap]

theorem cmpV_trans : ∀ a b c : Val, cmpV a b = .lt → cmpV b c = .lt → cmpV a c = .lt := by
  refine sizeInd (P := fun a => ∀ b c, cmpV a b = .lt → cmpV b c = .lt → cmpV a c = .lt) ?_
  intro a ih b c hab hbc
  have r1 := cmpV_rank_le hab
  have r2 := cmpV_rank_le hbc
  by_cases hac : a.rank = c.rank
  · have hr1 : a.rank = b.rank := by omega
    have hr2 : b.rank = c.rank := by omega
    have lexT : ∀ (fs gs hs : List Val), (∀ x ∈ fs, sizeOf x < sizeOf a) →
        lexBy cmpV fs gs = .lt → lexBy cmpV gs hs = .lt → lexBy cmpV fs hs = .lt :=
      fun fs gs hs hsz => lexBy_trans fs gs hs (fun x _ => cmpV_refl x)
        (fun x _ y _ => cmpV_eq x y) (fun x _ y _ => cmpV_eq x y)
        (fun x hx y _ z _ => ih x (hsz x hx) y z)
    cases a with
    | int x =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rw [cmpV_int] at hab hbc ⊢; exact cmpInt_lawful.trans _ _ _ hab hbc
    | bool x =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rw [cmpV_bool] at hab hbc ⊢; exact cmpBool_lawful.trans _ _ _ hab hbc
    | str s =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rw [cmpV_str] at hab hbc ⊢; exact (lexBy_lawful cmpNat_lawful).trans _ _ _ hab hbc
    | enum o v =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rw [cmpV_enum] at hab hbc ⊢
      exact then_trans (cmpNat_lawful.eq _ _) (cmpNat_lawful.eq _ _) (cmpNat_lawful.trans _ _ _)
        (cmpNat_lawful.trans _ _ _) hab hbc
    | record o fs =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i o2 gs o3 hs
      rw [cmpV_record] at hab hbc ⊢
      exact then_trans (cmpNat_lawful.eq _ _) (cmpNat_lawful.eq _ _) (cmpNat_lawful.trans _ _ _)
        (lexT fs gs hs (fun x hx => size_record hx)) hab hbc
    | message o c0 fs =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i o2 c2 gs o3 c3 hs
      rw [cmpV_message] at hab hbc ⊢
      exact then_trans (cmpNat_lawful.eq _ _) (cmpNat_lawful.eq _ _) (cmpNat_lawful.trans _ _ _)
        (then_trans ((lexBy_lawful cmpNat_lawful).eq _ _) ((lexBy_lawful cmpNat_lawful).eq _ _)
          ((lexBy_lawful cmpNat_lawful).trans _ _ _)
          (lexT fs gs hs (fun x hx => size_message hx))) hab hbc
    | tuple fs =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i gs hs
      rw [cmpV_tuple] at hab hbc ⊢; exact lexT fs gs hs (fun x hx => size_tuple hx) hab hbc
    | set fs =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i gs hs
      rw [cmpV_set] at hab hbc ⊢; exact lexT fs gs hs (fun x hx => size_set hx) hab hbc
    | list fs =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i gs hs
      rw [cmpV_list] at hab hbc ⊢; exact lexT fs gs hs (fun x hx => size_list hx) hab hbc
    | map ps =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rename_i qs ss
      rw [cmpV_map] at hab hbc ⊢
      exact lexBy_trans ps qs ss
        (fun p _ => cmpPair_refl (cmpV_refl p.1) (cmpV_refl p.2))
        (fun p _ q _ => cmpPair_eq (cmpV_eq p.1 q.1) (cmpV_eq p.2 q.2))
        (fun p _ q _ => cmpPair_eq (cmpV_eq p.1 q.1) (cmpV_eq p.2 q.2))
        (fun p hp q _ s _ => then_trans (cmpV_eq _ _) (cmpV_eq _ _)
          (ih p.1 (size_map_fst hp) q.1 s.1) (ih p.2 (size_map_snd hp) q.2 s.2)) hab hbc
    | func f =>
      cases b <;> (try (simp [Val.rank] at hr1; done))
      cases c <;> (try (simp [Val.rank] at hr2; done))
      rw [cmpV_func] at hab hbc ⊢; exact cmpNat_lawful.trans _ _ _ hab hbc
  · have : a.rank < c.rank := by omega
    rw [cmpV_rank hac]; exact cmpNat_lt_iff.2 this

/-- The derived `Ord` of `Value` is a total order. -/
theorem cmpV_lawful : Lawful cmpV := ⟨cmpV_refl, cmpV_eq, cmpV_swap, cmpV_trans⟩

/-! ## 4. Well-formed values; the old renaming (`permute_value` before the replacement) -/

/-- A value as the Rust code keeps it: the members of each set strictly sorted, the keys of each
map strictly sorted (`ValueSet::new`, `value_set.rs` 147-152, sorts and dedups; `ValueMap::new`,
`value_map.rs` 183-205, sorts by key and dedups; `insert`, `merge` and `from_sorted_*` keep the
order). -/
inductive WellFormed : Val → Prop
  | int (n : Int) : WellFormed (.int n)
  | bool (b : Bool) : WellFormed (.bool b)
  | str (s : List Nat) : WellFormed (.str s)
  | enum (o v : Nat) : WellFormed (.enum o v)
  | record (o : Nat) (fs : List Val) : (∀ x ∈ fs, WellFormed x) → WellFormed (.record o fs)
  | message (o : Nat) (c : List Nat) (fs : List Val) :
      (∀ x ∈ fs, WellFormed x) → WellFormed (.message o c fs)
  | tuple (fs : List Val) : (∀ x ∈ fs, WellFormed x) → WellFormed (.tuple fs)
  | set (fs : List Val) : (∀ x ∈ fs, WellFormed x) →
      fs.Pairwise (fun a b => cmpV a b = .lt) → WellFormed (.set fs)
  | list (fs : List Val) : (∀ x ∈ fs, WellFormed x) → WellFormed (.list fs)
  | map (ps : List (Val × Val)) : (∀ p ∈ ps, WellFormed p.1) → (∀ p ∈ ps, WellFormed p.2) →
      ps.Pairwise (fun p q => cmpV p.1 q.1 = .lt) → WellFormed (.map ps)
  | func (f : Nat) : WellFormed (.func f)

theorem wf_record {o : Nat} {fs : List Val} (h : WellFormed (.record o fs)) :
    ∀ x ∈ fs, WellFormed x := by cases h; assumption
theorem wf_message {o : Nat} {c : List Nat} {fs : List Val} (h : WellFormed (.message o c fs)) :
    ∀ x ∈ fs, WellFormed x := by cases h; assumption
theorem wf_tuple {fs : List Val} (h : WellFormed (.tuple fs)) : ∀ x ∈ fs, WellFormed x := by
  cases h; assumption
theorem wf_list {fs : List Val} (h : WellFormed (.list fs)) : ∀ x ∈ fs, WellFormed x := by
  cases h; assumption
theorem wf_set {fs : List Val} (h : WellFormed (.set fs)) :
    (∀ x ∈ fs, WellFormed x) ∧ fs.Pairwise (fun a b => cmpV a b = .lt) := by
  cases h with
  | set _ h1 h2 => exact ⟨h1, h2⟩
theorem wf_map {ps : List (Val × Val)} (h : WellFormed (.map ps)) :
    (∀ p ∈ ps, WellFormed p.1) ∧ (∀ p ∈ ps, WellFormed p.2) ∧
      ps.Pairwise (fun p q => cmpV p.1 q.1 = .lt) := by
  cases h with
  | map _ h1 h2 h3 => exact ⟨h1, h2, h3⟩

theorem cmpV_asymm {a b : Val} (h : cmpV a b = .lt) : ¬ cmpV b a = .lt := cmpV_lawful.asymm h

/-- The order of map pairs by key (`sort_by(|a, b| a.0.cmp(&b.0))`). -/
def keyCmp (p q : Val × Val) : Ordering := cmpV p.1 q.1

theorem keyCmp_swap (p q : Val × Val) : keyCmp q p = (keyCmp p q).swap := cmpV_swap p.1 q.1
theorem keyCmp_le_trans (p q s : Val × Val) (h1 : keyCmp p q ≠ .gt) (h2 : keyCmp q s ≠ .gt) :
    keyCmp p s ≠ .gt := cmpV_lawful.le_trans h1 h2

/-- `ValueSet::new` (`value_set.rs` 147-152): `sort_unstable`, then `dedup`. The test of `dedup`
(`==`, the derived `PartialEq`) is written as `cmpV a b = .eq`; `cmpV_eq` and `cmpV_refl` make the
two the same. -/
def setNew (xs : List Val) : List Val := dedupBy (fun a b => decide (cmpV a b = .eq)) (sortBy cmpV xs)

/-- `ValueMap::new` (`value_map.rs` 183-205): `sort_by` on the keys, then `dedup_by` on equal keys
(first key, last value). The Rust code skips both when the keys are already strictly sorted;
`mapNew_of_strict` shows that both leave such a list unchanged. -/
def mapNew (ps : List (Val × Val)) : List (Val × Val) := dedupKeyLast cmpV (sortBy keyCmp ps)

theorem mem_setNew {a : Val} {xs : List Val} : a ∈ setNew xs ↔ a ∈ xs := by
  unfold setNew
  rw [mem_dedupBy (fun a b h => cmpV_eq a b (of_decide_eq_true h)), mem_sortBy]

theorem setNew_strict (xs : List Val) : (setNew xs).Pairwise (fun a b => cmpV a b = .lt) :=
  strict_dedupBy cmpV_lawful _ (sorted_sortBy cmpV_swap (fun _ _ _ => cmpV_lawful.le_trans) xs)

theorem setNew_eq_sortBy {xs : List Val} (h : xs.Pairwise (fun a b => cmpV a b ≠ .eq)) :
    setNew xs = sortBy cmpV xs := by
  unfold setNew
  apply dedupBy_of_pairwise
  have hs : (sortBy cmpV xs).Pairwise (fun a b => cmpV a b ≠ .eq) :=
    pairwise_sortBy (fun a b hab he => hab (by rw [cmpV_swap, he]; rfl)) xs h
  exact pairwise_imp_mem hs (fun a _ b _ hab => decide_eq_false hab)

theorem setNew_of_strict {xs : List Val} (h : xs.Pairwise (fun a b => cmpV a b = .lt)) :
    setNew xs = xs := by
  rw [setNew_eq_sortBy (pairwise_imp_mem h (fun a _ b _ hab he => by rw [hab] at he; cases he)),
    sortBy_of_sorted xs h]

theorem setNew_unique {xs ys : List Val} (hs : ys.Pairwise (fun a b => cmpV a b = .lt))
    (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : setNew xs = ys :=
  sorted_unique (fun _ _ => cmpV_asymm) _ _ (setNew_strict xs) hs
    (fun a => mem_setNew.trans (hm a))

theorem sortKey_strict {ps : List (Val × Val)} (h : ps.Pairwise (fun p q => cmpV p.1 q.1 ≠ .eq)) :
    (sortBy keyCmp ps).Pairwise (fun p q => cmpV p.1 q.1 = .lt) :=
  pairwise_lt_of (c := keyCmp) _ (sorted_sortBy keyCmp_swap keyCmp_le_trans ps)
    (pairwise_sortBy (fun a b hab he => hab (by rw [keyCmp_swap, he]; rfl)) ps h)

theorem mapNew_eq_sortBy {ps : List (Val × Val)} (h : ps.Pairwise (fun p q => cmpV p.1 q.1 ≠ .eq)) :
    mapNew ps = sortBy keyCmp ps := by
  unfold mapNew
  apply dedupKeyLast_of_pairwise
  exact pairwise_sortBy (fun a b hab he => hab (by rw [cmpV_swap, he]; rfl)) ps h

theorem mapNew_of_strict {ps : List (Val × Val)} (h : ps.Pairwise (fun p q => cmpV p.1 q.1 = .lt)) :
    mapNew ps = ps := by
  rw [mapNew_eq_sortBy (pairwise_imp_mem h (fun a _ b _ hab he => by rw [hab] at he; cases he))]
  exact sortBy_of_sorted (c := keyCmp) ps h

theorem mapNew_unique {xs ys : List (Val × Val)} (hd : xs.Pairwise (fun p q => cmpV p.1 q.1 ≠ .eq))
    (hs : ys.Pairwise (fun p q => cmpV p.1 q.1 = .lt)) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) :
    mapNew xs = ys := by
  rw [mapNew_eq_sortBy hd]
  exact sorted_unique (fun _ _ => cmpV_asymm) _ _ (sortKey_strict hd) hs
    (fun a => (mem_sortBy xs).trans (hm a))

/-- A permutation of the symmetric values: `image` (`encode.rs` 12-17), the `BTreeMap` lookup with
`unwrap_or(variant)`, as a function of the owner (the enum) and the variant. -/
abbrev Perm := Nat → Nat → Nat

/-- `q` undoes `r`. -/
def LInv (q r : Perm) : Prop := ∀ o x, q o (r o x) = x

/-- The renamed copy: `SymmetryGroup::permute_value` before the replacement (the
old `src/explore/symmetry.rs`, lines 59-126): every value is rebuilt, a set through
`collect_set` (`ValueSet::new`), a map through `collect_map` (`ValueMap::new`). -/
def permute (r : Perm) (v : Val) : Val :=
  match v with
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .enum o x => .enum o (r o x)
  | .record o fs => .record o (fs.attach.map fun x => permute r x.1)
  | .message o c fs => .message o c (fs.attach.map fun x => permute r x.1)
  | .tuple fs => .tuple (fs.attach.map fun x => permute r x.1)
  | .set fs => .set (setNew (fs.attach.map fun x => permute r x.1))
  | .list fs => .list (fs.attach.map fun x => permute r x.1)
  | .map ps => .map (mapNew (ps.attach.map fun p => (permute r p.1.1, permute r p.1.2)))
  | .func f => .func f
termination_by sizeOf v
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

/-- A map pair, renamed. -/
def permPair (r : Perm) (p : Val × Val) : Val × Val := (permute r p.1, permute r p.2)

theorem permute_int (r : Perm) (n : Int) : permute r (.int n) = .int n := by rw [permute.eq_def]
theorem permute_bool (r : Perm) (b : Bool) : permute r (.bool b) = .bool b := by
  rw [permute.eq_def]
theorem permute_str (r : Perm) (s : List Nat) : permute r (.str s) = .str s := by
  rw [permute.eq_def]
theorem permute_func (r : Perm) (f : Nat) : permute r (.func f) = .func f := by
  rw [permute.eq_def]
theorem permute_enum (r : Perm) (o x : Nat) : permute r (.enum o x) = .enum o (r o x) := by
  rw [permute.eq_def]
theorem permute_record (r : Perm) (o : Nat) (fs : List Val) :
    permute r (.record o fs) = .record o (fs.map (permute r)) := by
  rw [permute.eq_def]; exact congrArg (Val.record o) (map_attach' fs (permute r))
theorem permute_message (r : Perm) (o : Nat) (c : List Nat) (fs : List Val) :
    permute r (.message o c fs) = .message o c (fs.map (permute r)) := by
  rw [permute.eq_def]; exact congrArg (Val.message o c) (map_attach' fs (permute r))
theorem permute_tuple (r : Perm) (fs : List Val) :
    permute r (.tuple fs) = .tuple (fs.map (permute r)) := by
  rw [permute.eq_def]; exact congrArg Val.tuple (map_attach' fs (permute r))
theorem permute_list (r : Perm) (fs : List Val) :
    permute r (.list fs) = .list (fs.map (permute r)) := by
  rw [permute.eq_def]; exact congrArg Val.list (map_attach' fs (permute r))
theorem permute_set (r : Perm) (fs : List Val) :
    permute r (.set fs) = .set (setNew (fs.map (permute r))) := by
  rw [permute.eq_def]; exact congrArg (fun l => Val.set (setNew l)) (map_attach' fs (permute r))
theorem permute_map (r : Perm) (ps : List (Val × Val)) :
    permute r (.map ps) = .map (mapNew (ps.map (permPair r))) := by
  rw [permute.eq_def]
  exact congrArg (fun l => Val.map (mapNew l)) (map_attach' ps (permPair r))

theorem rank_permute (r : Perm) (v : Val) : (permute r v).rank = v.rank := by
  cases v <;> rw [permute.eq_def] <;> rfl

/-- The renamed copy of a state (`permute_state`, `symmetry.rs` 140-151). -/
def permuteState (r : Perm) (s : List Val) : List Val := s.map (permute r)

/-! ## 5. The encoding (`encode_value`, `encoding.rs` 233-300) -/

/-- The parts of `encode_value` that both sides share and that this file does not look into:
`write_varint` (`encoding.rs` 205-211), the bytes of an `i64` after its tag (zigzag, then
`write_varint`), and the bytes of a function value (`encode_value` panics there). -/
structure Leaves where
  varint : Nat → List Nat
  int : Int → List Nat
  func : Nat → List Nat

/-- `encode_value` (`encoding.rs` 233-300), line by line: the tag byte, then the fields; the
members of a set and the pairs of a map in the order of the value (`values.iter()`). -/
def encode (E : Leaves) (v : Val) : List Nat :=
  match v with
  | .int n => [0] ++ E.int n
  | .bool false => [1]
  | .bool true => [2]
  | .str s => [3] ++ E.varint s.length ++ s
  | .enum o x => [4] ++ E.varint o ++ E.varint x
  | .set fs => [5] ++ E.varint fs.length ++ catMap (fun x => encode E x.1) fs.attach
  | .map ps => [6] ++ E.varint ps.length ++
      catMap (fun p => encode E p.1.1 ++ encode E p.1.2) ps.attach
  | .record o fs => [7] ++ E.varint o ++ E.varint fs.length ++
      catMap (fun x => encode E x.1) fs.attach
  | .list fs => [8] ++ E.varint fs.length ++ catMap (fun x => encode E x.1) fs.attach
  | .message o c fs => [9] ++ E.varint o ++ E.varint c.length ++ c ++ E.varint fs.length ++
      catMap (fun x => encode E x.1) fs.attach
  | .tuple fs => [10] ++ E.varint fs.length ++ catMap (fun x => encode E x.1) fs.attach
  | .func f => E.func f
termination_by sizeOf v
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

theorem encode_set (E : Leaves) (fs : List Val) :
    encode E (.set fs) = [5] ++ E.varint fs.length ++ catMap (encode E) fs := by
  rw [encode.eq_def]; exact congrArg (fun z => [5] ++ E.varint fs.length ++ z) (catMap_attach _ fs)
theorem encode_map (E : Leaves) (ps : List (Val × Val)) :
    encode E (.map ps) = [6] ++ E.varint ps.length ++
      catMap (fun p => encode E p.1 ++ encode E p.2) ps := by
  rw [encode.eq_def]
  exact congrArg (fun z => [6] ++ E.varint ps.length ++ z)
    (catMap_attach (fun p => encode E p.1 ++ encode E p.2) ps)
theorem encode_record (E : Leaves) (o : Nat) (fs : List Val) :
    encode E (.record o fs) = [7] ++ E.varint o ++ E.varint fs.length ++ catMap (encode E) fs := by
  rw [encode.eq_def]
  exact congrArg (fun z => [7] ++ E.varint o ++ E.varint fs.length ++ z) (catMap_attach _ fs)
theorem encode_list (E : Leaves) (fs : List Val) :
    encode E (.list fs) = [8] ++ E.varint fs.length ++ catMap (encode E) fs := by
  rw [encode.eq_def]; exact congrArg (fun z => [8] ++ E.varint fs.length ++ z) (catMap_attach _ fs)
theorem encode_message (E : Leaves) (o : Nat) (c : List Nat) (fs : List Val) :
    encode E (.message o c fs) = [9] ++ E.varint o ++ E.varint c.length ++ c ++
      E.varint fs.length ++ catMap (encode E) fs := by
  rw [encode.eq_def]
  exact congrArg (fun z => [9] ++ E.varint o ++ E.varint c.length ++ c ++ E.varint fs.length ++ z)
    (catMap_attach _ fs)
theorem encode_tuple (E : Leaves) (fs : List Val) :
    encode E (.tuple fs) = [10] ++ E.varint fs.length ++ catMap (encode E) fs := by
  rw [encode.eq_def]
  exact congrArg (fun z => [10] ++ E.varint fs.length ++ z) (catMap_attach _ fs)

/-- `EncodedState::encode` (`encoding.rs` 4-15): the number of values, then each value. -/
def encodeState (E : Leaves) (s : List Val) : List Nat := E.varint s.length ++ catMap (encode E) s

/-! ## 6. The new code (`src/explore/symmetry/encode.rs`) -/

/-- `moves` (`encode.rs` 37-50): true when the permutation changes the value. -/
def moves (r : Perm) (v : Val) : Bool :=
  match v with
  | .enum o x => decide (r o x ≠ x)
  | .record _ fs => fs.attach.any fun x => moves r x.1
  | .message _ _ fs => fs.attach.any fun x => moves r x.1
  | .tuple fs => fs.attach.any fun x => moves r x.1
  | .list fs => fs.attach.any fun x => moves r x.1
  | .set fs => fs.attach.any fun x => moves r x.1
  | .map ps => ps.attach.any fun p => moves r p.1.1 || moves r p.1.2
  | .int _ => false
  | .bool _ => false
  | .str _ => false
  | .func _ => false
termination_by sizeOf v
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

theorem moves_enum (r : Perm) (o x : Nat) : moves r (.enum o x) = decide (r o x ≠ x) := by
  rw [moves.eq_def]
theorem moves_record (r : Perm) (o : Nat) (fs : List Val) :
    moves r (.record o fs) = fs.any (moves r) := by
  rw [moves.eq_def]; exact any_attach' fs (moves r)
theorem moves_message (r : Perm) (o : Nat) (c : List Nat) (fs : List Val) :
    moves r (.message o c fs) = fs.any (moves r) := by
  rw [moves.eq_def]; exact any_attach' fs (moves r)
theorem moves_tuple (r : Perm) (fs : List Val) : moves r (.tuple fs) = fs.any (moves r) := by
  rw [moves.eq_def]; exact any_attach' fs (moves r)
theorem moves_list (r : Perm) (fs : List Val) : moves r (.list fs) = fs.any (moves r) := by
  rw [moves.eq_def]; exact any_attach' fs (moves r)
theorem moves_set (r : Perm) (fs : List Val) : moves r (.set fs) = fs.any (moves r) := by
  rw [moves.eq_def]; exact any_attach' fs (moves r)
theorem moves_map (r : Perm) (ps : List (Val × Val)) :
    moves r (.map ps) = ps.any (fun p => moves r p.1 || moves r p.2) := by
  rw [moves.eq_def]; exact any_attach' ps (fun p => moves r p.1 || moves r p.2)

/-- `cmp_permuted` (`encode.rs` 55-88) with `cmp_items` (101-109) and `members` / `pairs`
(112-130) written in place, as the recursion needs them. -/
def cmpPermuted (r : Perm) (a b : Val) : Ordering :=
  match a, b with
  | .enum lo lv, .enum ro rv => (cmpNat lo ro).then (cmpNat (r lo lv) (r ro rv))
  | .record lo l, .record ro m =>
    (cmpNat lo ro).then (lexBy (fun x y => cmpPermuted r x.1 y.1) l.attach m.attach)
  | .message lo ln l, .message ro rn m =>
    ((cmpNat lo ro).then (lexBy cmpNat ln rn)).then
      (lexBy (fun x y => cmpPermuted r x.1 y.1) l.attach m.attach)
  | .tuple l, .tuple m => lexBy (fun x y => cmpPermuted r x.1 y.1) l.attach m.attach
  | .list l, .list m => lexBy (fun x y => cmpPermuted r x.1 y.1) l.attach m.attach
  | .set l, .set m =>
    lexBy (fun x y => cmpPermuted r x.1 y.1)
      (if l.any (moves r) then sortBy (fun x y => cmpPermuted r x.1 y.1) l.attach else l.attach)
      (if m.any (moves r) then sortBy (fun x y => cmpPermuted r x.1 y.1) m.attach else m.attach)
  | .map l, .map m =>
    lexBy (fun p q => (cmpPermuted r p.1.1 q.1.1).then (cmpPermuted r p.1.2 q.1.2))
      (if l.any (fun p => moves r p.1) then sortBy (fun p q => cmpPermuted r p.1.1 q.1.1) l.attach
        else l.attach)
      (if m.any (fun p => moves r p.1) then sortBy (fun p q => cmpPermuted r p.1.1 q.1.1) m.attach
        else m.attach)
  | a, b => (cmpNat a.rank b.rank).then (cmpV a b)
termination_by max (sizeOf a) (sizeOf b)
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2; have h2 := List.sizeOf_lt_of_mem y.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2; have h2 := List.sizeOf_lt_of_mem q.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p; obtain ⟨⟨k2, v2⟩, _⟩ := q
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

/-- `members` (`encode.rs` 112-118): sorted by `cmp_permuted` only when a member moves. -/
def members (r : Perm) (l : List Val) : List Val :=
  if l.any (moves r) then sortBy (cmpPermuted r) l else l

/-- `pairs` (`encode.rs` 121-130): sorted by the permuted key only when a key moves. -/
def pairs (r : Perm) (ps : List (Val × Val)) : List (Val × Val) :=
  if ps.any (fun p => moves r p.1) then sortBy (fun p q => cmpPermuted r p.1 q.1) ps else ps

theorem mem_members {r : Perm} {l : List Val} {x : Val} (h : x ∈ members r l) : x ∈ l := by
  unfold members at h; split at h
  · exact (mem_sortBy l).1 h
  · exact h

theorem mem_pairs {r : Perm} {l : List (Val × Val)} {p : Val × Val} (h : p ∈ pairs r l) :
    p ∈ l := by
  unfold pairs at h; split at h
  · exact (mem_sortBy l).1 h
  · exact h

theorem length_members (r : Perm) (l : List Val) : (members r l).length = l.length := by
  unfold members; split
  · exact length_sortBy l
  · rfl

theorem length_pairs (r : Perm) (l : List (Val × Val)) : (pairs r l).length = l.length := by
  unfold pairs; split
  · exact length_sortBy l
  · rfl

theorem cmpPermuted_enum (r : Perm) (lo lv ro rv : Nat) :
    cmpPermuted r (.enum lo lv) (.enum ro rv) = (cmpNat lo ro).then (cmpNat (r lo lv) (r ro rv)) := by
  rw [cmpPermuted.eq_def]
theorem cmpPermuted_record (r : Perm) (lo ro : Nat) (l m : List Val) :
    cmpPermuted r (.record lo l) (.record ro m) = (cmpNat lo ro).then (lexBy (cmpPermuted r) l m) := by
  rw [cmpPermuted.eq_def]
  exact congrArg (Ordering.then (cmpNat lo ro)) (lexBy_attach (cmpPermuted r) l m)
theorem cmpPermuted_message (r : Perm) (lo ro : Nat) (ln rn : List Nat) (l m : List Val) :
    cmpPermuted r (.message lo ln l) (.message ro rn m) =
      ((cmpNat lo ro).then (lexBy cmpNat ln rn)).then (lexBy (cmpPermuted r) l m) := by
  rw [cmpPermuted.eq_def]
  exact congrArg (Ordering.then ((cmpNat lo ro).then (lexBy cmpNat ln rn)))
    (lexBy_attach (cmpPermuted r) l m)
theorem cmpPermuted_tuple (r : Perm) (l m : List Val) :
    cmpPermuted r (.tuple l) (.tuple m) = lexBy (cmpPermuted r) l m := by
  rw [cmpPermuted.eq_def]; exact lexBy_attach (cmpPermuted r) l m
theorem cmpPermuted_list (r : Perm) (l m : List Val) :
    cmpPermuted r (.list l) (.list m) = lexBy (cmpPermuted r) l m := by
  rw [cmpPermuted.eq_def]; exact lexBy_attach (cmpPermuted r) l m
theorem cmpPermuted_set (r : Perm) (l m : List Val) :
    cmpPermuted r (.set l) (.set m) = lexBy (cmpPermuted r) (members r l) (members r m) := by
  rw [cmpPermuted.eq_def]
  refine (lexBy_map (cmpPermuted r) Subtype.val Subtype.val _ _).trans ?_
  rw [attachSort_val, attachSort_val]
  all_goals rfl
theorem cmpPermuted_map (r : Perm) (l m : List (Val × Val)) :
    cmpPermuted r (.map l) (.map m) =
      lexBy (fun p q => (cmpPermuted r p.1 q.1).then (cmpPermuted r p.2 q.2))
        (pairs r l) (pairs r m) := by
  rw [cmpPermuted.eq_def]
  refine (lexBy_map (fun p q : Val × Val => (cmpPermuted r p.1 q.1).then (cmpPermuted r p.2 q.2))
    Subtype.val Subtype.val _ _).trans ?_
  rw [attachSort_val (fun p q : Val × Val => cmpPermuted r p.1 q.1),
    attachSort_val (fun p q : Val × Val => cmpPermuted r p.1 q.1)]
  all_goals rfl

/-- The last arm of `cmp_permuted` (`encode.rs` 85-86): two variants compare their position. -/
theorem cmpPermuted_rank (r : Perm) {a b : Val} (h : a.rank ≠ b.rank) :
    cmpPermuted r a b = cmpNat a.rank b.rank := by
  cases a <;> cases b <;> first
    | exact absurd rfl h
    | (rw [cmpPermuted.eq_def]; exact then_ne _ (fun he => h (cmpNat_lawful.eq _ _ he)))

/-- `encode_permuted` (`encode.rs` 134-184) with `encode_items` (186-191) written in place. -/
def encodePermuted (E : Leaves) (r : Perm) (v : Val) : List Nat :=
  match v with
  | .enum o x => encode E (.enum o (r o x))
  | .set fs =>
    if moves r (.set fs) then
      [5] ++ E.varint fs.length ++
        catMap (fun x => encodePermuted E r x.1)
          (if fs.any (moves r) then sortBy (fun x y => cmpPermuted r x.1 y.1) fs.attach
            else fs.attach)
    else encode E (.set fs)
  | .map ps =>
    if moves r (.map ps) then
      [6] ++ E.varint ps.length ++
        catMap (fun p => encodePermuted E r p.1.1 ++ encodePermuted E r p.1.2)
          (if ps.any (fun p => moves r p.1) then
            sortBy (fun p q => cmpPermuted r p.1.1 q.1.1) ps.attach else ps.attach)
    else encode E (.map ps)
  | .record o fs => [7] ++ E.varint o ++
      (E.varint fs.length ++ catMap (fun x => encodePermuted E r x.1) fs.attach)
  | .message o c fs => [9] ++ E.varint o ++ E.varint c.length ++ c ++
      (E.varint fs.length ++ catMap (fun x => encodePermuted E r x.1) fs.attach)
  | .list fs => [8] ++ (E.varint fs.length ++ catMap (fun x => encodePermuted E r x.1) fs.attach)
  | .tuple fs => [10] ++ (E.varint fs.length ++ catMap (fun x => encodePermuted E r x.1) fs.attach)
  | .int n => encode E (.int n)
  | .bool b => encode E (.bool b)
  | .str s => encode E (.str s)
  | .func f => encode E (.func f)
termination_by sizeOf v
decreasing_by
  all_goals first
    | (have h1 := List.sizeOf_lt_of_mem x.2
       simp only [Val.record.sizeOf_spec, Val.message.sizeOf_spec, Val.tuple.sizeOf_spec,
         Val.set.sizeOf_spec, Val.list.sizeOf_spec] at *
       omega)
    | (have h1 := List.sizeOf_lt_of_mem p.2
       obtain ⟨⟨k1, v1⟩, _⟩ := p
       simp only [Val.map.sizeOf_spec, Prod.mk.sizeOf_spec] at *
       omega)

theorem encodePermuted_set (E : Leaves) (r : Perm) (fs : List Val) :
    encodePermuted E r (.set fs) =
      if moves r (.set fs) then
        [5] ++ E.varint fs.length ++ catMap (encodePermuted E r) (members r fs)
      else encode E (.set fs) := by
  rw [encodePermuted.eq_def]
  simp only []
  rw [catMap_map (encodePermuted E r) Subtype.val, attachSort_val]
  rfl
theorem encodePermuted_map (E : Leaves) (r : Perm) (ps : List (Val × Val)) :
    encodePermuted E r (.map ps) =
      if moves r (.map ps) then
        [6] ++ E.varint ps.length ++
          catMap (fun p => encodePermuted E r p.1 ++ encodePermuted E r p.2) (pairs r ps)
      else encode E (.map ps) := by
  rw [encodePermuted.eq_def]
  simp only []
  rw [catMap_map (fun p : Val × Val => encodePermuted E r p.1 ++ encodePermuted E r p.2)
    Subtype.val, attachSort_val (fun p q : Val × Val => cmpPermuted r p.1 q.1)]
  rfl

theorem encodePermuted_record (E : Leaves) (r : Perm) (o : Nat) (fs : List Val) :
    encodePermuted E r (.record o fs) =
      [7] ++ E.varint o ++ (E.varint fs.length ++ catMap (encodePermuted E r) fs) := by
  rw [encodePermuted.eq_def]
  exact congrArg (fun z => [7] ++ E.varint o ++ (E.varint fs.length ++ z)) (catMap_attach _ fs)
theorem encodePermuted_message (E : Leaves) (r : Perm) (o : Nat) (c : List Nat) (fs : List Val) :
    encodePermuted E r (.message o c fs) = [9] ++ E.varint o ++ E.varint c.length ++ c ++
      (E.varint fs.length ++ catMap (encodePermuted E r) fs) := by
  rw [encodePermuted.eq_def]
  exact congrArg (fun z => [9] ++ E.varint o ++ E.varint c.length ++ c ++ (E.varint fs.length ++ z))
    (catMap_attach _ fs)
theorem encodePermuted_list (E : Leaves) (r : Perm) (fs : List Val) :
    encodePermuted E r (.list fs) = [8] ++ (E.varint fs.length ++ catMap (encodePermuted E r) fs) := by
  rw [encodePermuted.eq_def]
  exact congrArg (fun z => [8] ++ (E.varint fs.length ++ z)) (catMap_attach _ fs)
theorem encodePermuted_tuple (E : Leaves) (r : Perm) (fs : List Val) :
    encodePermuted E r (.tuple fs) = [10] ++ (E.varint fs.length ++ catMap (encodePermuted E r) fs) := by
  rw [encodePermuted.eq_def]
  exact congrArg (fun z => [10] ++ (E.varint fs.length ++ z)) (catMap_attach _ fs)

/-- The bytes of a state that `canonical_from` writes for one permutation (`symmetry.rs` 174-178). -/
def encodePermutedState (E : Leaves) (r : Perm) (s : List Val) : List Nat :=
  E.varint s.length ++ catMap (encodePermuted E r) s

/-- Composition of two permutations: `r` after `q`. -/
def comp (r q : Perm) : Perm := fun o x => r o (q o x)

theorem lt_max_l {x a b : Nat} (h : x < a) : x < max a b := by omega
theorem lt_max_r {x a b : Nat} (h : x < b) : x < max a b := by omega

theorem map_congr' {α β : Type} {f g : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.map_cons, h x mem_head, map_congr' xs (fun a ha => h a (mem_tail ha))]

theorem map_inj_on {α β : Type} {f : α → β} {S : α → Prop}
    (hf : ∀ a b, S a → S b → f a = f b → a = b) :
    ∀ l1 l2 : List α, (∀ a ∈ l1, S a) → (∀ a ∈ l2, S a) → l1.map f = l2.map f → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l1, b :: l2, h1, h2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf a b (h1 a mem_head) (h2 b mem_head) h.1,
      map_inj_on hf l1 l2 (fun x hx => h1 x (mem_tail hx)) (fun x hx => h2 x (mem_tail hx)) h.2]

/-! ## 7. Theorem 6: the shortcuts of the code -/

/-- The identity permutation moves nothing. -/
theorem moves_id {e : Perm} (he : ∀ o x, e o x = x) : ∀ v, moves e v = false := by
  refine sizeInd ?_
  intro v ih
  cases v with
  | int n => rw [moves.eq_def]
  | bool b => rw [moves.eq_def]
  | str s => rw [moves.eq_def]
  | func f => rw [moves.eq_def]
  | enum o x => rw [moves_enum, he]; simp
  | record o fs =>
    rw [moves_record, List.any_eq_false]; intro x hx; rw [ih x (size_record hx)]; simp
  | message o c fs =>
    rw [moves_message, List.any_eq_false]; intro x hx; rw [ih x (size_message hx)]; simp
  | tuple fs => rw [moves_tuple, List.any_eq_false]; intro x hx; rw [ih x (size_tuple hx)]; simp
  | set fs => rw [moves_set, List.any_eq_false]; intro x hx; rw [ih x (size_set hx)]; simp
  | list fs => rw [moves_list, List.any_eq_false]; intro x hx; rw [ih x (size_list hx)]; simp
  | map ps =>
    rw [moves_map, List.any_eq_false]; intro p hp
    rw [ih p.1 (size_map_fst hp), ih p.2 (size_map_snd hp)]; simp

/-- THEOREM 6b. A value that the permutation does not move (`moves` is false) is left as it is:
the renamed copy is the value itself. -/
theorem permute_of_not_moves (r : Perm) :
    ∀ v, WellFormed v → moves r v = false → permute r v = v := by
  refine sizeInd (P := fun v => WellFormed v → moves r v = false → permute r v = v) ?_
  intro v ih hv hm
  cases v with
  | int n => exact permute_int r n
  | bool b => exact permute_bool r b
  | str s => exact permute_str r s
  | func f => exact permute_func r f
  | enum o x =>
    rw [moves_enum] at hm
    have h1 := of_decide_eq_false hm
    have h2 : r o x = x := by omega
    rw [permute_enum, h2]
  | record o fs =>
    rw [moves_record, List.any_eq_false] at hm
    rw [permute_record, map_eq_self fs (fun x hx =>
      ih x (size_record hx) (wf_record hv x hx) (by simpa using hm x hx))]
  | message o c fs =>
    rw [moves_message, List.any_eq_false] at hm
    rw [permute_message, map_eq_self fs (fun x hx =>
      ih x (size_message hx) (wf_message hv x hx) (by simpa using hm x hx))]
  | tuple fs =>
    rw [moves_tuple, List.any_eq_false] at hm
    rw [permute_tuple, map_eq_self fs (fun x hx =>
      ih x (size_tuple hx) (wf_tuple hv x hx) (by simpa using hm x hx))]
  | list fs =>
    rw [moves_list, List.any_eq_false] at hm
    rw [permute_list, map_eq_self fs (fun x hx =>
      ih x (size_list hx) (wf_list hv x hx) (by simpa using hm x hx))]
  | set fs =>
    obtain ⟨hf, hs⟩ := wf_set hv
    rw [moves_set, List.any_eq_false] at hm
    rw [permute_set, map_eq_self fs (fun x hx =>
      ih x (size_set hx) (hf x hx) (by simpa using hm x hx)), setNew_of_strict hs]
  | map ps =>
    obtain ⟨hk, hvv, hs⟩ := wf_map hv
    rw [moves_map, List.any_eq_false] at hm
    have hp : ∀ p ∈ ps, permPair r p = p := by
      intro p hp
      have h := hm p hp
      have h1 : moves r p.1 = false := by revert h; cases moves r p.1 <;> simp
      have h2 : moves r p.2 = false := by revert h; cases moves r p.2 <;> simp
      exact Prod.ext (ih p.1 (size_map_fst hp) (hk p hp) h1) (ih p.2 (size_map_snd hp) (hvv p hp) h2)
    rw [permute_map, map_eq_self ps hp, mapNew_of_strict hs]

/-- The identity permutation gives the value itself. -/
theorem permute_id {e : Perm} (he : ∀ o x, e o x = x) (v : Val) (hv : WellFormed v) :
    permute e v = v :=
  permute_of_not_moves e v hv (moves_id he v)

/-! ## 8. Inverse, injectivity, well-formedness, composition of the renaming -/

theorem distinct_vals {f : Val → Val} {fs : List Val}
    (hs : fs.Pairwise (fun a b => cmpV a b = .lt))
    (hinj : ∀ x ∈ fs, ∀ y ∈ fs, f x = f y → x = y) :
    (fs.map f).Pairwise (fun a b => cmpV a b ≠ .eq) := by
  rw [List.pairwise_map]
  exact pairwise_imp_mem hs (fun a ha b hb hlt he => by
    rw [hinj a ha b hb (cmpV_eq _ _ he), cmpV_refl] at hlt; cases hlt)

theorem distinct_keys {f : Val × Val → Val × Val} {ps : List (Val × Val)}
    (hs : ps.Pairwise (fun p q => cmpV p.1 q.1 = .lt))
    (hinj : ∀ p ∈ ps, ∀ p' ∈ ps, (f p).1 = (f p').1 → p.1 = p'.1) :
    (ps.map f).Pairwise (fun p q => cmpV p.1 q.1 ≠ .eq) := by
  rw [List.pairwise_map]
  exact pairwise_imp_mem hs (fun p hp p' hp' hlt he => by
    rw [hinj p hp p' hp' (cmpV_eq _ _ he), cmpV_refl] at hlt; cases hlt)

/-- When `q` undoes `r` on the variants, the renaming by `q` undoes the renaming by `r`. -/
theorem permute_left_inv {q r : Perm} (h : LInv q r) :
    ∀ v, WellFormed v → permute q (permute r v) = v := by
  refine sizeInd (P := fun v => WellFormed v → permute q (permute r v) = v) ?_
  intro v ih hv
  cases v with
  | int n => rw [permute_int, permute_int]
  | bool b => rw [permute_bool, permute_bool]
  | str s => rw [permute_str, permute_str]
  | func f => rw [permute_func, permute_func]
  | enum o x => rw [permute_enum, permute_enum, h]
  | record o fs =>
    rw [permute_record, permute_record, List.map_map]
    exact congrArg (Val.record o)
      (map_eq_self fs (fun x hx => ih x (size_record hx) (wf_record hv x hx)))
  | message o c fs =>
    rw [permute_message, permute_message, List.map_map]
    exact congrArg (Val.message o c)
      (map_eq_self fs (fun x hx => ih x (size_message hx) (wf_message hv x hx)))
  | tuple fs =>
    rw [permute_tuple, permute_tuple, List.map_map]
    exact congrArg Val.tuple (map_eq_self fs (fun x hx => ih x (size_tuple hx) (wf_tuple hv x hx)))
  | list fs =>
    rw [permute_list, permute_list, List.map_map]
    exact congrArg Val.list (map_eq_self fs (fun x hx => ih x (size_list hx) (wf_list hv x hx)))
  | set fs =>
    obtain ⟨hf, hs⟩ := wf_set hv
    rw [permute_set, permute_set]
    refine congrArg Val.set (setNew_unique hs ?_)
    intro a
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rw [mem_setNew, List.mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      rw [ih x (size_set hx) (hf x hx)]; exact hx
    · intro ha
      exact ⟨permute r a, mem_setNew.2 (List.mem_map.2 ⟨a, ha, rfl⟩), ih a (size_set ha) (hf a ha)⟩
  | map ps =>
    obtain ⟨hk, hvv, hs⟩ := wf_map hv
    have back : ∀ p ∈ ps, permPair q (permPair r p) = p := fun p hp =>
      Prod.ext (ih p.1 (size_map_fst hp) (hk p hp)) (ih p.2 (size_map_snd hp) (hvv p hp))
    have injr : ∀ p ∈ ps, ∀ p' ∈ ps, (permPair r p).1 = (permPair r p').1 → p.1 = p'.1 := by
      intro p hp p' hp' e
      have e2 := congrArg (permute q) e
      have k1 : permute q (permPair r p).1 = p.1 := ih p.1 (size_map_fst hp) (hk p hp)
      have k2 : permute q (permPair r p').1 = p'.1 := ih p'.1 (size_map_fst hp') (hk p' hp')
      rw [k1, k2] at e2; exact e2
    rw [permute_map, permute_map, mapNew_eq_sortBy (distinct_keys (f := permPair r) hs injr)]
    refine congrArg Val.map (mapNew_unique ?_ hs ?_)
    · rw [List.pairwise_map]
      refine pairwise_sortBy (R := fun a b => cmpV (permPair q a).1 (permPair q b).1 ≠ .eq)
        (fun a b hab he => hab (by rw [cmpV_swap, he]; rfl)) _ ?_
      rw [List.pairwise_map]
      exact pairwise_imp_mem hs (fun p hp p' hp' hlt he => by
        have he' : cmpV (permPair q (permPair r p)).1 (permPair q (permPair r p')).1 = .eq := he
        rw [back p hp, back p' hp'] at he'
        rw [he'] at hlt; cases hlt)
    · intro a
      rw [List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        rw [mem_sortBy, List.mem_map] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        rw [back p hp]; exact hp
      · intro ha
        exact ⟨permPair r a, (mem_sortBy _).2 (List.mem_map.2 ⟨a, ha, rfl⟩), back a ha⟩

/-- The renaming by a permutation that has an inverse is injective on well-formed values. -/
theorem permute_inj {q r : Perm} (hq : LInv q r) {a b : Val} (ha : WellFormed a)
    (hb : WellFormed b) (h : permute r a = permute r b) : a = b := by
  rw [← permute_left_inv hq a ha, ← permute_left_inv hq b hb, h]

/-- The renamed copy of a well-formed value is well formed. -/
theorem permute_wf (r q : Perm) (hq : LInv q r) :
    ∀ v, WellFormed v → WellFormed (permute r v) := by
  refine sizeInd (P := fun v => WellFormed v → WellFormed (permute r v)) ?_
  intro v ih hv
  cases v with
  | int n => rw [permute_int]; exact WellFormed.int n
  | bool b => rw [permute_bool]; exact WellFormed.bool b
  | str s => rw [permute_str]; exact WellFormed.str s
  | func f => rw [permute_func]; exact WellFormed.func f
  | enum o x => rw [permute_enum]; exact WellFormed.enum o _
  | record o fs =>
    rw [permute_record]
    refine WellFormed.record o _ (fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ih y (size_record hy) (wf_record hv y hy)
  | message o c fs =>
    rw [permute_message]
    refine WellFormed.message o c _ (fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ih y (size_message hy) (wf_message hv y hy)
  | tuple fs =>
    rw [permute_tuple]
    refine WellFormed.tuple _ (fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ih y (size_tuple hy) (wf_tuple hv y hy)
  | list fs =>
    rw [permute_list]
    refine WellFormed.list _ (fun x hx => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ih y (size_list hy) (wf_list hv y hy)
  | set fs =>
    obtain ⟨hf, _⟩ := wf_set hv
    rw [permute_set]
    refine WellFormed.set _ (fun x hx => ?_) (setNew_strict _)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_setNew.1 hx)
    exact ih y (size_set hy) (hf y hy)
  | map ps =>
    obtain ⟨hk, hvv, hs⟩ := wf_map hv
    have hd := distinct_keys (f := permPair r) hs
      (fun p hp p' hp' e => permute_inj hq (hk p hp) (hk p' hp') e)
    rw [permute_map, mapNew_eq_sortBy hd]
    refine WellFormed.map _ (fun p hp => ?_) (fun p hp => ?_) (sortKey_strict hd)
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 ((mem_sortBy _).1 hp)
      exact ih p0.1 (size_map_fst hp0) (hk p0 hp0)
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 ((mem_sortBy _).1 hp)
      exact ih p0.2 (size_map_snd hp0) (hvv p0 hp0)

/-- Renaming by `q`, then by `r`, is renaming by `comp r q`. -/
theorem permute_comp {r q r' q' : Perm} (hr : LInv r' r) (hq : LInv q' q) :
    ∀ v, WellFormed v → permute r (permute q v) = permute (comp r q) v := by
  have hrq : LInv (comp q' r') (comp r q) := fun o x => by simp only [comp]; rw [hr, hq]
  refine sizeInd (P := fun v => WellFormed v → permute r (permute q v) = permute (comp r q) v) ?_
  intro v ih hv
  cases v with
  | int n => rw [permute_int, permute_int, permute_int]
  | bool b => rw [permute_bool, permute_bool, permute_bool]
  | str s => rw [permute_str, permute_str, permute_str]
  | func f => rw [permute_func, permute_func, permute_func]
  | enum o x => rw [permute_enum, permute_enum, permute_enum]; rfl
  | record o fs =>
    rw [permute_record, permute_record, permute_record, List.map_map]
    exact congrArg (Val.record o)
      (map_congr' fs (fun x hx => ih x (size_record hx) (wf_record hv x hx)))
  | message o c fs =>
    rw [permute_message, permute_message, permute_message, List.map_map]
    exact congrArg (Val.message o c)
      (map_congr' fs (fun x hx => ih x (size_message hx) (wf_message hv x hx)))
  | tuple fs =>
    rw [permute_tuple, permute_tuple, permute_tuple, List.map_map]
    exact congrArg Val.tuple (map_congr' fs (fun x hx => ih x (size_tuple hx) (wf_tuple hv x hx)))
  | list fs =>
    rw [permute_list, permute_list, permute_list, List.map_map]
    exact congrArg Val.list (map_congr' fs (fun x hx => ih x (size_list hx) (wf_list hv x hx)))
  | set fs =>
    obtain ⟨hf, _⟩ := wf_set hv
    rw [permute_set, permute_set, permute_set]
    refine congrArg Val.set (setNew_unique (setNew_strict _) ?_)
    intro a
    rw [mem_setNew, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_setNew.1 hb)
      exact ⟨x, hx, (ih x (size_set hx) (hf x hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨permute q x, mem_setNew.2 (List.mem_map.2 ⟨x, hx, rfl⟩), ih x (size_set hx) (hf x hx)⟩
  | map ps =>
    obtain ⟨hk, hvv, hs⟩ := wf_map hv
    have both : ∀ p ∈ ps, permPair r (permPair q p) = permPair (comp r q) p := fun p hp =>
      Prod.ext (ih p.1 (size_map_fst hp) (hk p hp)) (ih p.2 (size_map_snd hp) (hvv p hp))
    have hdq := distinct_keys (f := permPair q) hs
      (fun p hp p' hp' e => permute_inj hq (hk p hp) (hk p' hp') e)
    have hdrq := distinct_keys (f := permPair (comp r q)) hs
      (fun p hp p' hp' e => permute_inj hrq (hk p hp) (hk p' hp') e)
    rw [permute_map, permute_map, permute_map, mapNew_eq_sortBy hdq]
    refine congrArg Val.map ?_
    rw [mapNew_eq_sortBy hdrq]
    apply mapNew_unique ?_ (sortKey_strict hdrq) ?_
    · rw [List.pairwise_map]
      refine pairwise_sortBy (R := fun a b => cmpV (permPair r a).1 (permPair r b).1 ≠ .eq)
        (fun a b hab he => hab (by rw [cmpV_swap, he]; rfl)) _ ?_
      rw [List.pairwise_map]
      have h2 := List.pairwise_map.1 hdrq
      exact pairwise_imp_mem h2 (fun p hp p' hp' hne => by
        have e1 : (permPair r (permPair q p)).1 = (permPair (comp r q) p).1 := by rw [both p hp]
        have e2 : (permPair r (permPair q p')).1 = (permPair (comp r q) p').1 := by rw [both p' hp']
        show cmpV (permPair r (permPair q p)).1 (permPair r (permPair q p')).1 ≠ .eq
        rw [e1, e2]; exact hne)
    · intro a
      rw [mem_sortBy, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((mem_sortBy _).1 hb)
        exact ⟨p, hp, (both p hp).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨permPair q p, (mem_sortBy _).2 (List.mem_map.2 ⟨p, hp, rfl⟩), both p hp⟩

theorem permuteState_comp {r q r' q' : Perm} (hr : LInv r' r) (hq : LInv q' q) (s : List Val)
    (hs : ∀ v ∈ s, WellFormed v) : permuteState r (permuteState q s) = permuteState (comp r q) s := by
  unfold permuteState; rw [List.map_map]
  exact map_congr' s (fun v hv => permute_comp hr hq v (hs v hv))

theorem permuteState_left_inv {q r : Perm} (h : LInv q r) (s : List Val)
    (hs : ∀ v ∈ s, WellFormed v) : permuteState q (permuteState r s) = s := by
  unfold permuteState; rw [List.map_map]
  exact map_eq_self s (fun v hv => permute_left_inv h v (hs v hv))

theorem permuteState_wf (r q : Perm) (hq : LInv q r) (s : List Val) (hs : ∀ v ∈ s, WellFormed v) :
    ∀ v ∈ permuteState r s, WellFormed v := by
  intro v hv
  unfold permuteState at hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  exact permute_wf r q hq w (hs w hw)

/-! ## 9. Theorem 1: `cmp_permuted` is the order of the renamed values -/

theorem members_spec (r q : Perm) (hq : LInv q r) (fs : List Val) (hf : ∀ x ∈ fs, WellFormed x)
    (hs : fs.Pairwise (fun a b => cmpV a b = .lt))
    (hc : ∀ x ∈ fs, ∀ y ∈ fs, cmpPermuted r x y = cmpV (permute r x) (permute r y)) :
    (members r fs).map (permute r) = setNew (fs.map (permute r)) := by
  unfold members
  by_cases hm : fs.any (moves r) = true
  · rw [if_pos hm, sortBy_congr fs hc, sortBy_map cmpV (permute r) fs,
      setNew_eq_sortBy (distinct_vals (f := permute r) hs
        (fun x hx y hy e => permute_inj hq (hf x hx) (hf y hy) e))]
  · rw [if_neg hm]
    have hm2 : fs.any (moves r) = false := by simpa using hm
    rw [List.any_eq_false] at hm2
    rw [map_eq_self fs (fun x hx => permute_of_not_moves r x (hf x hx) (by simpa using hm2 x hx)),
      setNew_of_strict hs]

theorem pairs_spec (r q : Perm) (hq : LInv q r) (ps : List (Val × Val))
    (hk : ∀ p ∈ ps, WellFormed p.1) (hs : ps.Pairwise (fun p p' => cmpV p.1 p'.1 = .lt))
    (hc : ∀ p ∈ ps, ∀ p' ∈ ps, cmpPermuted r p.1 p'.1 = cmpV (permute r p.1) (permute r p'.1)) :
    (pairs r ps).map (permPair r) = mapNew (ps.map (permPair r)) := by
  have injr : ∀ p ∈ ps, ∀ p' ∈ ps, (permPair r p).1 = (permPair r p').1 → p.1 = p'.1 :=
    fun p hp p' hp' e => permute_inj hq (hk p hp) (hk p' hp') e
  unfold pairs
  by_cases hm : ps.any (fun p => moves r p.1) = true
  · rw [if_pos hm, sortBy_congr ps (d := fun p p' => keyCmp (permPair r p) (permPair r p')) hc,
      sortBy_map keyCmp (permPair r) ps, mapNew_eq_sortBy (distinct_keys hs injr)]
  · rw [if_neg hm]
    have hm2 : ps.any (fun p => moves r p.1) = false := by simpa using hm
    rw [List.any_eq_false] at hm2
    have hkeys : ∀ p ∈ ps, permute r p.1 = p.1 := fun p hp =>
      permute_of_not_moves r p.1 (hk p hp) (by simpa using hm2 p hp)
    symm
    apply mapNew_of_strict
    rw [List.pairwise_map]
    exact pairwise_imp_mem hs (fun p hp p' hp' hlt => by
      show cmpV (permute r p.1) (permute r p'.1) = .lt
      rw [hkeys p hp, hkeys p' hp']; exact hlt)

/-- THEOREM 1. `cmp_permuted r a b` is the derived order of the renamed values
`permute r a` and `permute r b`, for well-formed values and a permutation with an inverse. -/
theorem cmpPermuted_eq (r q : Perm) (hq : LInv q r) :
    ∀ a b : Val, WellFormed a → WellFormed b →
      cmpPermuted r a b = cmpV (permute r a) (permute r b) := by
  refine sizeInd2 (P := fun a b => WellFormed a → WellFormed b →
    cmpPermuted r a b = cmpV (permute r a) (permute r b)) ?_
  intro a b ih ha hb
  by_cases hr : a.rank = b.rank
  · cases a with
    | int x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [permute_int, permute_int, cmpPermuted.eq_def]
      all_goals rfl
    | bool x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [permute_bool, permute_bool, cmpPermuted.eq_def]
      all_goals rfl
    | str x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [permute_str, permute_str, cmpPermuted.eq_def]
      all_goals rfl
    | func x =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [permute_func, permute_func, cmpPermuted.eq_def]
      all_goals rfl
    | enum o v =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rw [cmpPermuted_enum, permute_enum, permute_enum, cmpV_enum]
    | record o fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i o' gs
      have hfa := wf_record ha; have hfb := wf_record hb
      rw [cmpPermuted_record, permute_record, permute_record, cmpV_record, ← lexBy_map,
        lexBy_congr fs gs (fun x hx y hy => ih x y (lt_max_l (size_record hx))
          (lt_max_r (size_record hy)) (hfa x hx) (hfb y hy))]
    | message o c fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i o' c' gs
      have hfa := wf_message ha; have hfb := wf_message hb
      rw [cmpPermuted_message, permute_message, permute_message, cmpV_message, ← lexBy_map,
        lexBy_congr fs gs (fun x hx y hy => ih x y (lt_max_l (size_message hx))
          (lt_max_r (size_message hy)) (hfa x hx) (hfb y hy)), then_assoc]
    | tuple fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      have hfa := wf_tuple ha; have hfb := wf_tuple hb
      rw [cmpPermuted_tuple, permute_tuple, permute_tuple, cmpV_tuple, ← lexBy_map,
        lexBy_congr fs gs (fun x hx y hy => ih x y (lt_max_l (size_tuple hx))
          (lt_max_r (size_tuple hy)) (hfa x hx) (hfb y hy))]
    | list fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      have hfa := wf_list ha; have hfb := wf_list hb
      rw [cmpPermuted_list, permute_list, permute_list, cmpV_list, ← lexBy_map,
        lexBy_congr fs gs (fun x hx y hy => ih x y (lt_max_l (size_list hx))
          (lt_max_r (size_list hy)) (hfa x hx) (hfb y hy))]
    | set fs =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i gs
      obtain ⟨hfa, hsa⟩ := wf_set ha
      obtain ⟨hfb, hsb⟩ := wf_set hb
      rw [cmpPermuted_set, permute_set, permute_set, cmpV_set,
        ← members_spec r q hq fs hfa hsa (fun x hx y hy => ih x y (lt_max_l (size_set hx))
          (lt_max_l (size_set hy)) (hfa x hx) (hfa y hy)),
        ← members_spec r q hq gs hfb hsb (fun x hx y hy => ih x y (lt_max_r (size_set hx))
          (lt_max_r (size_set hy)) (hfb x hx) (hfb y hy)),
        ← lexBy_map,
        lexBy_congr (members r fs) (members r gs) (fun x hx y hy => ih x y
          (lt_max_l (size_set (mem_members hx))) (lt_max_r (size_set (mem_members hy)))
          (hfa x (mem_members hx)) (hfb y (mem_members hy)))]
    | map ps =>
      cases b <;> (try (simp [Val.rank] at hr; done))
      rename_i qs
      obtain ⟨hka, hva, hsa⟩ := wf_map ha
      obtain ⟨hkb, hvb, hsb⟩ := wf_map hb
      rw [cmpPermuted_map, permute_map, permute_map, cmpV_map,
        ← pairs_spec r q hq ps hka hsa (fun p hp p' hp' => ih p.1 p'.1
          (lt_max_l (size_map_fst hp)) (lt_max_l (size_map_fst hp')) (hka p hp) (hka p' hp')),
        ← pairs_spec r q hq qs hkb hsb (fun p hp p' hp' => ih p.1 p'.1
          (lt_max_r (size_map_fst hp)) (lt_max_r (size_map_fst hp')) (hkb p hp) (hkb p' hp')),
        ← lexBy_map]
      apply lexBy_congr
      intro p hp p' hp'
      have hp0 := mem_pairs hp
      have hp0' := mem_pairs hp'
      show (cmpPermuted r p.1 p'.1).then (cmpPermuted r p.2 p'.2) =
        (cmpV (permute r p.1) (permute r p'.1)).then (cmpV (permute r p.2) (permute r p'.2))
      rw [ih p.1 p'.1 (lt_max_l (size_map_fst hp0)) (lt_max_r (size_map_fst hp0'))
          (hka p hp0) (hkb p' hp0'),
        ih p.2 p'.2 (lt_max_l (size_map_snd hp0)) (lt_max_r (size_map_snd hp0'))
          (hva p hp0) (hvb p' hp0')]
  · rw [cmpPermuted_rank r hr,
      cmpV_rank (by rw [rank_permute, rank_permute]; exact hr), rank_permute, rank_permute]

/-- `cmp_permuted` is a total order on well-formed values (what `sort_by` needs). -/
theorem cmpPermuted_total (r q : Perm) (hq : LInv q r) {a b c : Val}
    (ha : WellFormed a) (hb : WellFormed b) (hc : WellFormed c) :
    cmpPermuted r a a = .eq ∧ (cmpPermuted r a b = .eq → a = b) ∧
      cmpPermuted r b a = (cmpPermuted r a b).swap ∧
      (cmpPermuted r a b = .lt → cmpPermuted r b c = .lt → cmpPermuted r a c = .lt) := by
  rw [cmpPermuted_eq r q hq a a ha ha, cmpPermuted_eq r q hq a b ha hb,
    cmpPermuted_eq r q hq b a hb ha, cmpPermuted_eq r q hq b c hb hc,
    cmpPermuted_eq r q hq a c ha hc]
  exact ⟨cmpV_refl _, fun h => permute_inj hq ha hb (cmpV_eq _ _ h), cmpV_swap _ _,
    cmpV_trans _ _ _⟩

/-- Every arrangement of the members of a set that is strictly sorted by `cmp_permuted` is
`members r l`: so any correct sort (`sort_by` included) gives the list of the model. -/
theorem members_unique (r q : Perm) (hq : LInv q r) (l out : List Val)
    (hf : ∀ x ∈ l, WellFormed x) (hs : l.Pairwise (fun a b => cmpV a b = .lt))
    (hm : ∀ a, a ∈ out ↔ a ∈ l)
    (hsorted : out.Pairwise (fun a b => cmpPermuted r a b = .lt)) : out = members r l := by
  apply map_inj_on (f := permute r) (S := fun x => x ∈ l)
    (fun a b ha hb e => permute_inj hq (hf a ha) (hf b hb) e) out (members r l)
    (fun a ha => (hm a).1 ha) (fun a ha => mem_members ha)
  rw [members_spec r q hq l hf hs (fun x hx y hy => cmpPermuted_eq r q hq x y (hf x hx) (hf y hy))]
  refine (setNew_unique ?_ ?_).symm
  · rw [List.pairwise_map]
    exact pairwise_imp_mem hsorted (fun a ha b hb h => by
      rw [← cmpPermuted_eq r q hq a b (hf a ((hm a).1 ha)) (hf b ((hm b).1 hb))]; exact h)
  · intro x
    rw [List.mem_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).2 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).1 hy, rfl⟩

/-- The same for the pairs of a map, sorted by `cmp_permuted` on their keys. -/
theorem pairs_unique (r q : Perm) (hq : LInv q r) (ps out : List (Val × Val))
    (hk : ∀ p ∈ ps, WellFormed p.1) (hv : ∀ p ∈ ps, WellFormed p.2)
    (hs : ps.Pairwise (fun p p' => cmpV p.1 p'.1 = .lt))
    (hm : ∀ a, a ∈ out ↔ a ∈ ps)
    (hsorted : out.Pairwise (fun p p' => cmpPermuted r p.1 p'.1 = .lt)) : out = pairs r ps := by
  have injr : ∀ p ∈ ps, ∀ p' ∈ ps, (permPair r p).1 = (permPair r p').1 → p.1 = p'.1 :=
    fun p hp p' hp' e => permute_inj hq (hk p hp) (hk p' hp') e
  apply map_inj_on (f := permPair r) (S := fun x => x ∈ ps)
    (fun a b ha hb e => Prod.ext (permute_inj hq (hk a ha) (hk b hb) (congrArg Prod.fst e))
      (permute_inj hq (hv a ha) (hv b hb) (congrArg Prod.snd e))) out (pairs r ps)
    (fun a ha => (hm a).1 ha) (fun a ha => mem_pairs ha)
  rw [pairs_spec r q hq ps hk hs
    (fun p hp p' hp' => cmpPermuted_eq r q hq p.1 p'.1 (hk p hp) (hk p' hp'))]
  refine (mapNew_unique (distinct_keys hs injr) ?_ ?_).symm
  · rw [List.pairwise_map]
    exact pairwise_imp_mem hsorted (fun a ha b hb h => by
      show cmpV (permute r a.1) (permute r b.1) = .lt
      rw [← cmpPermuted_eq r q hq a.1 b.1 (hk a ((hm a).1 ha)) (hk b ((hm b).1 hb))]; exact h)
  · intro x
    rw [List.mem_map, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).2 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).1 hy, rfl⟩

/-! ## 10. Theorem 2: `encode_permuted` writes the encoding of the renamed value -/

/-- THEOREM 2 (the statement that decides safety). For a well-formed value and a permutation
with an inverse, `encode_permuted` writes the bytes that `encode_value` writes for the renamed
copy that the old code built. -/
theorem encodePermuted_eq (E : Leaves) (r q : Perm) (hq : LInv q r) :
    ∀ v, WellFormed v → encodePermuted E r v = encode E (permute r v) := by
  refine sizeInd (P := fun v => WellFormed v → encodePermuted E r v = encode E (permute r v)) ?_
  intro v ih hv
  cases v with
  | int n => rw [permute_int, encodePermuted.eq_def]
  | bool b => rw [permute_bool, encodePermuted.eq_def]
  | str s => rw [permute_str, encodePermuted.eq_def]
  | func f => rw [permute_func, encodePermuted.eq_def]
  | enum o x => rw [permute_enum, encodePermuted.eq_def]
  | record o fs =>
    have hf := wf_record hv
    rw [encodePermuted_record, permute_record, encode_record, List.length_map, ← catMap_map,
      catMap_congr fs (fun x hx => ih x (size_record hx) (hf x hx))]
    simp only [List.append_assoc]
  | message o c fs =>
    have hf := wf_message hv
    rw [encodePermuted_message, permute_message, encode_message, List.length_map, ← catMap_map,
      catMap_congr fs (fun x hx => ih x (size_message hx) (hf x hx))]
    simp only [List.append_assoc]
  | list fs =>
    have hf := wf_list hv
    rw [encodePermuted_list, permute_list, encode_list, List.length_map, ← catMap_map,
      catMap_congr fs (fun x hx => ih x (size_list hx) (hf x hx))]
    simp only [List.append_assoc]
  | tuple fs =>
    have hf := wf_tuple hv
    rw [encodePermuted_tuple, permute_tuple, encode_tuple, List.length_map, ← catMap_map,
      catMap_congr fs (fun x hx => ih x (size_tuple hx) (hf x hx))]
    simp only [List.append_assoc]
  | set fs =>
    obtain ⟨hf, hs⟩ := wf_set hv
    rw [encodePermuted_set]
    by_cases hm : moves r (.set fs) = true
    · rw [if_pos hm, permute_set, encode_set,
        ← members_spec r q hq fs hf hs
          (fun x hx y hy => cmpPermuted_eq r q hq x y (hf x hx) (hf y hy)),
        List.length_map, length_members, ← catMap_map,
        catMap_congr (members r fs)
          (fun x hx => ih x (size_set (mem_members hx)) (hf x (mem_members hx)))]
    · rw [if_neg hm, permute_of_not_moves r (.set fs) hv (by simpa using hm)]
  | map ps =>
    obtain ⟨hk, hvv, hs⟩ := wf_map hv
    rw [encodePermuted_map]
    by_cases hm : moves r (.map ps) = true
    · rw [if_pos hm, permute_map, encode_map,
        ← pairs_spec r q hq ps hk hs
          (fun p hp p' hp' => cmpPermuted_eq r q hq p.1 p'.1 (hk p hp) (hk p' hp')),
        List.length_map, length_pairs, ← catMap_map]
      congr 1
      apply catMap_congr
      intro p hp
      have hp0 := mem_pairs hp
      show encodePermuted E r p.1 ++ encodePermuted E r p.2 =
        encode E (permute r p.1) ++ encode E (permute r p.2)
      rw [ih p.1 (size_map_fst hp0) (hk p hp0), ih p.2 (size_map_snd hp0) (hvv p hp0)]
    · rw [if_neg hm, permute_of_not_moves r (.map ps) hv (by simpa using hm)]

/-- THEOREM 6a. The identity permutation writes the encoding of the value itself. -/
theorem encodePermuted_id (E : Leaves) {e : Perm} (he : ∀ o x, e o x = x) (v : Val)
    (hv : WellFormed v) : encodePermuted E e v = encode E v := by
  rw [encodePermuted_eq E e e (fun o x => by rw [he, he]) v hv, permute_id he v hv]

/-- Theorem 2 for a state: the bytes of one candidate of `canonical_from`. -/
theorem encodePermutedState_eq (E : Leaves) (r q : Perm) (hq : LInv q r) (s : List Val)
    (hs : ∀ v ∈ s, WellFormed v) :
    encodePermutedState E r s = encodeState E (permuteState r s) := by
  unfold encodePermutedState encodeState permuteState
  rw [List.length_map, ← catMap_map,
    catMap_congr s (fun v hv => encodePermuted_eq E r q hq v (hs v hv))]

/-! ## 11. Theorem 3: the key is the least candidate (`canonical_from`, `symmetry.rs` 163-187) -/

/-- The loop of `canonical_from`: the permutation at `idx` (the identity) is skipped; a candidate
replaces the best one when its bytes are less (`buffer.as_slice() < best`, the order of `[u8]`).
`best = none` stands for "the concrete encoding". -/
def canonLoop (cand : Perm → List Nat) (idx : Nat) (concrete : List Nat) :
    Nat → List Perm → Option (List Nat) → Option (List Nat)
  | _, [], best => best
  | i, r :: rs, best =>
    if i = idx then canonLoop cand idx concrete (i + 1) rs best
    else canonLoop cand idx concrete (i + 1) rs
      (if lexBy cmpNat (cand r) (best.getD concrete) = .lt then some (cand r) else best)

/-- `SymmetryGroup::canonical_from(state, concrete)`. -/
def canonicalFrom (E : Leaves) (G : List Perm) (idx : Nat) (s : List Val)
    (concrete : List Nat) : List Nat :=
  (canonLoop (fun r => encodePermutedState E r s) idx concrete 0 G none).getD concrete

theorem loop_spec (cand : Perm → List Nat) (idx : Nat) (concrete : List Nat) :
    ∀ (rs : List Perm) (i : Nat) (best : Option (List Nat)),
      lexBy cmpNat ((canonLoop cand idx concrete i rs best).getD concrete)
          (best.getD concrete) ≠ .gt ∧
      (∀ j r, rs[j]? = some r → i + j ≠ idx →
        lexBy cmpNat ((canonLoop cand idx concrete i rs best).getD concrete) (cand r) ≠ .gt) ∧
      ((canonLoop cand idx concrete i rs best).getD concrete = best.getD concrete ∨
        ∃ r ∈ rs, (canonLoop cand idx concrete i rs best).getD concrete = cand r)
  | [], _, best => by
    refine ⟨?_, fun _ _ h _ => by simp at h, Or.inl rfl⟩
    show lexBy cmpNat (best.getD concrete) (best.getD concrete) ≠ .gt
    rw [(lexBy_lawful cmpNat_lawful).refl]; decide
  | r :: rs, i, best => by
    have L := lexBy_lawful cmpNat_lawful
    simp only [canonLoop]
    by_cases hi : i = idx
    · rw [if_pos hi]
      obtain ⟨h1, h2, h3⟩ := loop_spec cand idx concrete rs (i + 1) best
      refine ⟨h1, fun j r' hj hne => ?_, ?_⟩
      · cases j with
        | zero => exact absurd hi (by omega)
        | succ k => exact h2 k r' (by simpa using hj) (by omega)
      · rcases h3 with h | ⟨r', hr', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨r', mem_tail hr', h⟩
    · rw [if_neg hi]
      generalize hb : (if lexBy cmpNat (cand r) (best.getD concrete) = .lt then some (cand r)
        else best) = best'
      obtain ⟨h1, h2, h3⟩ := loop_spec cand idx concrete rs (i + 1) best'
      have k1 : lexBy cmpNat (best'.getD concrete) (best.getD concrete) ≠ .gt := by
        rw [← hb]
        split
        · rename_i hlt
          show lexBy cmpNat (cand r) (best.getD concrete) ≠ .gt
          rw [hlt]; decide
        · rw [L.refl]; decide
      have k2 : lexBy cmpNat (best'.getD concrete) (cand r) ≠ .gt := by
        rw [← hb]
        split
        · show lexBy cmpNat (cand r) (cand r) ≠ .gt
          rw [L.refl]; decide
        · rename_i hlt; exact L.le_of_not_lt hlt
      refine ⟨L.le_trans h1 k1, fun j r' hj hne => ?_, ?_⟩
      · cases j with
        | zero =>
          have e : r = r' := by simpa using hj
          rw [← e]; exact L.le_trans h1 k2
        | succ k => exact h2 k r' (by simpa using hj) (by omega)
      · rcases h3 with h | ⟨r', hr', h⟩
        · rw [h, ← hb]
          split
          · exact Or.inr ⟨r, mem_head, rfl⟩
          · exact Or.inl rfl
        · exact Or.inr ⟨r', mem_tail hr', h⟩

/-- THEOREM 3. With the identity at `idx` and `concrete` the encoding of the state (what both
callers pass: `successor.rs` 277 and 303, `initial_encoding.rs` 83 and 89), the key of `s` is
the encoding of a renamed copy of `s` by a member of `G`, and no member of `G` gives a smaller
encoding. -/
theorem canonical_key (E : Leaves) (G : List Perm) (idx : Nat) (e : Perm) (s : List Val)
    (hid : G[idx]? = some e) (he : ∀ o x, e o x = x)
    (hinv : ∀ r ∈ G, ∃ q, LInv q r) (hs : ∀ v ∈ s, WellFormed v) :
    (∃ r ∈ G, canonicalFrom E G idx s (encodeState E s) = encodeState E (permuteState r s)) ∧
    (∀ r ∈ G, lexBy cmpNat (canonicalFrom E G idx s (encodeState E s))
      (encodeState E (permuteState r s)) ≠ .gt) := by
  have hcand : ∀ r ∈ G, encodePermutedState E r s = encodeState E (permuteState r s) := by
    intro r hr
    obtain ⟨q, hq⟩ := hinv r hr
    exact encodePermutedState_eq E r q hq s hs
  have hconc : encodeState E s = encodeState E (permuteState e s) := by
    unfold permuteState
    rw [map_eq_self s (fun v hv => permute_id he v (hs v hv))]
  have he_mem : e ∈ G := List.mem_iff_getElem?.2 ⟨idx, hid⟩
  obtain ⟨h1, h2, h3⟩ :=
    loop_spec (fun r => encodePermutedState E r s) idx (encodeState E s) G 0 none
  unfold canonicalFrom
  refine ⟨?_, ?_⟩
  · rcases h3 with h | ⟨r, hr, h⟩
    · exact ⟨e, he_mem, by rw [h]; exact hconc⟩
    · exact ⟨r, hr, by rw [h]; exact hcand r hr⟩
  · intro r hr
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
    by_cases hji : j = idx
    · rw [hji, hid] at hj
      cases hj
      rw [← hconc]; exact h1
    · rw [← hcand r hr]; exact h2 j r hj (by omega)

/-! ## 12. Theorems 4 and 5: soundness and completeness of the key -/

/-- THEOREM 4 (soundness: no false "Holds"). Two well-formed states with equal keys are renamed
copies of each other by a member of `G`. Hypotheses: `G` holds the identity at `idx`; each member
has an inverse in `G` (both ways); `G` is closed under composition; the encoding of a
well-formed state is injective. -/
theorem key_sound (E : Leaves) (G : List Perm) (idx : Nat) (e : Perm)
    (hid : G[idx]? = some e) (he : ∀ o x, e o x = x)
    (hinv : ∀ r ∈ G, ∃ q ∈ G, LInv q r ∧ LInv r q)
    (hcomp : ∀ r ∈ G, ∀ q ∈ G, ∃ t ∈ G, ∀ o x, t o x = comp r q o x)
    (henc : ∀ s t : List Val, (∀ v ∈ s, WellFormed v) → (∀ v ∈ t, WellFormed v) →
      encodeState E s = encodeState E t → s = t)
    (s t : List Val) (hs : ∀ v ∈ s, WellFormed v) (ht : ∀ v ∈ t, WellFormed v)
    (hkey : canonicalFrom E G idx s (encodeState E s) = canonicalFrom E G idx t (encodeState E t)) :
    ∃ g ∈ G, permuteState g s = t := by
  have hinv1 : ∀ r ∈ G, ∃ q, LInv q r := fun r hr =>
    match hinv r hr with
    | ⟨q, _, hq, _⟩ => ⟨q, hq⟩
  obtain ⟨⟨r1, hr1, k1⟩, _⟩ := canonical_key E G idx e s hid he hinv1 hs
  obtain ⟨⟨r2, hr2, k2⟩, _⟩ := canonical_key E G idx e t hid he hinv1 ht
  obtain ⟨q1, _, hq1, _⟩ := hinv r1 hr1
  obtain ⟨q2, hq2G, hq2, hq2'⟩ := hinv r2 hr2
  have heq : permuteState r1 s = permuteState r2 t :=
    henc _ _ (permuteState_wf r1 q1 hq1 s hs) (permuteState_wf r2 q2 hq2 t ht)
      (by rw [← k1, ← k2]; exact hkey)
  obtain ⟨g, hg, hgc⟩ := hcomp q2 hq2G r1 hr1
  refine ⟨g, hg, ?_⟩
  have hgf : g = comp q2 r1 := funext fun o => funext fun x => hgc o x
  rw [hgf, ← permuteState_comp hq2' hq1 s hs, heq, permuteState_left_inv hq2 t ht]

/-- THEOREM 5 (completeness: the reduction works). Two well-formed states of one orbit
(`t` is the renamed copy of `s` by a member of `G`) get the same key, when `G` is a group. -/
theorem key_complete (E : Leaves) (G : List Perm) (idx : Nat) (e : Perm)
    (hid : G[idx]? = some e) (he : ∀ o x, e o x = x)
    (hinv : ∀ r ∈ G, ∃ q ∈ G, LInv q r ∧ LInv r q)
    (hcomp : ∀ r ∈ G, ∀ q ∈ G, ∃ t ∈ G, ∀ o x, t o x = comp r q o x)
    (s t : List Val) (hs : ∀ v ∈ s, WellFormed v) (ht : ∀ v ∈ t, WellFormed v)
    (g : Perm) (hg : g ∈ G) (hst : permuteState g s = t) :
    canonicalFrom E G idx s (encodeState E s) = canonicalFrom E G idx t (encodeState E t) := by
  have L := lexBy_lawful cmpNat_lawful
  have hinv1 : ∀ r ∈ G, ∃ q, LInv q r := fun r hr =>
    match hinv r hr with
    | ⟨q, _, hq, _⟩ => ⟨q, hq⟩
  obtain ⟨⟨r1, hr1, k1⟩, low1⟩ := canonical_key E G idx e s hid he hinv1 hs
  obtain ⟨⟨r2, hr2, k2⟩, low2⟩ := canonical_key E G idx e t hid he hinv1 ht
  obtain ⟨g', hg'G, hg', hg''⟩ := hinv g hg
  obtain ⟨q1, _, hq1, _⟩ := hinv r1 hr1
  obtain ⟨q2, _, hq2, _⟩ := hinv r2 hr2
  obtain ⟨h1, hh1, hh1c⟩ := hcomp r2 hr2 g hg
  have c1 : encodeState E (permuteState r2 t) = encodeState E (permuteState h1 s) := by
    have : h1 = comp r2 g := funext fun o => funext fun x => hh1c o x
    rw [this, ← hst, permuteState_comp hq2 hg' s hs]
  obtain ⟨h2, hh2, hh2c⟩ := hcomp r1 hr1 g' hg'G
  have c2 : encodeState E (permuteState r1 s) = encodeState E (permuteState h2 t) := by
    have : h2 = comp r1 g' := funext fun o => funext fun x => hh2c o x
    have hl : LInv (comp g q1) (comp r1 g') := fun o x => by simp only [comp]; rw [hq1, hg'']
    have hr1eq : comp (comp r1 g') g = r1 :=
      funext fun o => funext fun x => by simp only [comp]; rw [hg']
    rw [this, ← hst, permuteState_comp hl hg' s hs, hr1eq]
  have le1 : lexBy cmpNat (canonicalFrom E G idx s (encodeState E s))
      (canonicalFrom E G idx t (encodeState E t)) ≠ .gt := by
    rw [k2, c1]; exact low1 h1 hh1
  have le2 : lexBy cmpNat (canonicalFrom E G idx t (encodeState E t))
      (canonicalFrom E G idx s (encodeState E s)) ≠ .gt := by
    rw [k1, c2]; exact low2 h2 hh2
  apply L.eq
  rw [L.swap] at le2
  generalize lexBy cmpNat (canonicalFrom E G idx s (encodeState E s))
    (canonicalFrom E G idx t (encodeState E t)) = o at le1 le2 ⊢
  cases o
  · exact absurd rfl le2
  · rfl
  · exact absurd rfl le1

end Talia.CanonicalKey
