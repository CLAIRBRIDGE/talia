import Talia.Ref.Inst

/-!
# The reference: Boolean states, enum cases, and the values of a trace

Language reference,
"Values and collections".

THE RULE.
- A state holds an integer, a Boolean or a case of an enum type (`SKind`). The state of the entry
  is a list of integers (`Sem.lean`, `St`): a `Bool` state holds 0 (`False`) or 1 (`True`), an
  enum state the code of its case. A read decodes the slot by the kind of its state
  (`readName_state`, `decodeVal`), a write and the `init` encode the value (`encodeVal`); a value
  of another kind is a fault (`encode_kind_fault`), and a write then a read gives the value back
  (`decode_encode`).
- THE CODE OF A CASE (`caseCode`): the cases of every enum type of the project in one list, the
  types in the order of the files and of the text, the cases of a type in the order of the text:
  the code of the case `i` of the type `T` is the count of the cases of the types before `T`,
  plus `i` (`caseCode_offset`). So two cases have one code only when they are one case of one
  type (`caseCode_inj`): `==` of two cases is the equality of the checker, which compares the type
  and the place of the case (`src/explore/mod.rs`, `Value::Enum`), and `<` follows the order of the
  text inside a type (language reference, "value order").
- A case is read as a `const` of the file that declares its type, with its code (`withCases`).
- THE VALUE OF A LEAF OF A TRACE (`slotValue`): an integer in an `Int` state, a Boolean in a `Bool`
  state, the name of a case OF THE STATE'S OWN TYPE in an enum state; any other leaf is no value
  of the state. `slotValue_sound`: the slot that it gives decodes to the value that the leaf
  denotes.

LIMIT (the first one): a case is its integer code, so an integer written into an enum
state, or a case written into an `Int` state, gets a meaning here, where the type check of the
checker refuses the model (`src/check/types.rs`). A fault of that type check is not found by this
reference.
-/

namespace Talia.Ref

/-! ## Encode and decode -/

/-- A WRITE THEN A READ GIVES THE VALUE BACK, for each kind of state. -/
theorem decode_encode {k : SKind} {v : Val} {i : Int} (h : encodeVal k v = .ok i) :
    decodeVal k i = .ok v := by
  cases k with
  | int =>
    cases v with
    | int a =>
      simp only [encodeVal, asInt] at h
      cases h
      rfl
    | bool _ => simp [encodeVal, asInt] at h
    | set _ => simp [encodeVal, asInt] at h
  | bool =>
    cases v with
    | bool b =>
      simp only [encodeVal] at h
      cases h
      cases b <;> rfl
    | int _ => cases h
    | set _ => cases h
  | enum T =>
    cases v with
    | int a =>
      simp only [encodeVal] at h
      cases h
      rfl
    | bool _ => cases h
    | set _ => cases h

/-- `True` is 1 and `False` is 0 in a `Bool` state. -/
theorem encode_bool (b : Bool) : encodeVal .bool (.bool b) = .ok (if b then 1 else 0) := rfl

/-- A Boolean slot is 0 or 1: any other integer is a fault, never a Boolean. -/
theorem decode_bool {i : Int} {v : Val} (h : decodeVal .bool i = .ok v) :
    (i = 0 ∧ v = .bool false) ∨ (i = 1 ∧ v = .bool true) := by
  simp only [decodeVal] at h
  by_cases h0 : i = 0
  · rw [if_pos h0] at h
    cases h
    exact Or.inl ⟨h0, rfl⟩
  · rw [if_neg h0] at h
    by_cases h1 : i = 1
    · rw [if_pos h1] at h
      cases h
      exact Or.inr ⟨h1, rfl⟩
    · rw [if_neg h1] at h
      cases h

/-- A VALUE OF ANOTHER KIND IS A FAULT: an integer into a `Bool` state, a Boolean into an `Int`
state or into an enum state, a set into any state. -/
theorem encode_kind_fault (i : Int) (b : Bool) (vs : List Int) (T : String) :
    (∃ e, encodeVal .bool (.int i) = .error e) ∧ (∃ e, encodeVal .int (.bool b) = .error e) ∧
      (∃ e, encodeVal (.enum T) (.bool b) = .error e) ∧
      (∃ e, encodeVal .bool (.set vs) = .error e) ∧ (∃ e, encodeVal .int (.set vs) = .error e) ∧
      (∃ e, encodeVal (.enum T) (.set vs) = .error e) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A READ OF A STATE is its slot, decoded by the kind of the state. -/
theorem readName_state (w : World) (n : Nat) (c : Ctx) (x : String) (primed : Bool) (s t : St)
    (d : StateDecl) (h : c.find x = .state d) :
    readName w (n + 1) c [] x primed s t =
      (curState w n c x (if primed then t else s) >>= decodeVal d.kind) := by
  simp only [readName, h]

/-! ## The codes of the cases -/

/-- The enum types of a project: each type with its cases, in the order of the files and of the
text. -/
abbrev EnumTable := List (String × List String)

/-- The place of a case in the list of the cases of its type (the first place, if the list holds
it twice). -/
def codeIn (c : String) : List String → Option Nat
  | [] => none
  | x :: xs => if x == c then some 0 else (codeIn c xs).map (· + 1)

/-- THE CODE OF THE CASE `c` OF THE TYPE `T`: the count of the cases of the types before `T`, plus
the place of `c` in `T` (the first type named `T`). -/
def caseCode : EnumTable → String → String → Option Int
  | [], _, _ => none
  | (T', cs) :: rest, T, c =>
    if T' == T then (codeIn c cs).map (fun (i : Nat) => (i : Int))
    else (caseCode rest T c).map (· + cs.length)

/-- The place of a case is a place of the list, and the case is there. -/
theorem codeIn_spec {c : String} : ∀ {cs : List String} {i : Nat}, codeIn c cs = some i →
    ∃ h : i < cs.length, cs[i] = c
  | [], _, h => by simp [codeIn] at h
  | x :: xs, i, h => by
    simp only [codeIn] at h
    by_cases hx : x = c
    · rw [if_pos (by simpa using hx)] at h
      cases h
      exact ⟨by simp, by simpa using hx⟩
    · rw [if_neg (by simpa using hx)] at h
      cases hr : codeIn c xs with
      | none => simp [hr] at h
      | some j =>
        simp only [hr, Option.map, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hg⟩ := codeIn_spec hr
        exact ⟨by simp; omega, by simpa using hg⟩

/-- One step of `caseCode`. -/
theorem caseCode_cons (U : String) (cs : List String) (rest : EnumTable) (T c : String) :
    caseCode ((U, cs) :: rest) T c =
      if U == T then (codeIn c cs).map (fun (i : Nat) => (i : Int))
      else (caseCode rest T c).map (· + (cs.length : Int)) := rfl

/-- The code of the first type with the name. -/
theorem caseCode_head {U : String} {cs : List String} {rest : EnumTable} {T c : String} {k : Int}
    (hT : (U == T) = true) (h : caseCode ((U, cs) :: rest) T c = some k) :
    ∃ i, codeIn c cs = some i ∧ (i : Int) = k := by
  rw [caseCode_cons, if_pos hT] at h
  cases hc : codeIn c cs with
  | none => simp [hc] at h
  | some i =>
    simp only [hc, Option.map, Option.some.injEq] at h
    exact ⟨i, rfl, h⟩

/-- The code of a later type. -/
theorem caseCode_tail {U : String} {cs : List String} {rest : EnumTable} {T c : String} {k : Int}
    (hT : ¬ (U == T) = true) (h : caseCode ((U, cs) :: rest) T c = some k) :
    ∃ j, caseCode rest T c = some j ∧ j + (cs.length : Int) = k := by
  rw [caseCode_cons, if_neg hT] at h
  cases hc : caseCode rest T c with
  | none => simp [hc] at h
  | some j =>
    simp only [hc, Option.map, Option.some.injEq] at h
    exact ⟨j, rfl, h⟩

/-- A code is not negative. -/
theorem caseCode_nonneg : ∀ {tbl : EnumTable} {T c : String} {k : Int}, caseCode tbl T c = some k → 0 ≤ k
  | [], _, _, _, h => by simp [caseCode] at h
  | (U, cs) :: rest, T, c, k, h => by
    by_cases hT : (U == T) = true
    · obtain ⟨i, _, hi⟩ := caseCode_head hT h
      omega
    · obtain ⟨j, hj, hk⟩ := caseCode_tail hT h
      have := caseCode_nonneg hj
      omega

/-- The code of a case of the first type is below the count of its cases. -/
theorem codeIn_lt {c : String} {cs : List String} {i : Nat} (h : codeIn c cs = some i) :
    i < cs.length := (codeIn_spec h).1

/-- TWO CASES HAVE ONE CODE ONLY WHEN THEY ARE ONE CASE OF ONE TYPE. (Codes from 0 in each type
would make the first cases of two types equal, and this statement false.) -/
theorem caseCode_inj : ∀ {tbl : EnumTable} {T T' c c' : String} {k : Int},
    caseCode tbl T c = some k → caseCode tbl T' c' = some k → T = T' ∧ c = c'
  | [], _, _, _, _, _, h, _ => by simp [caseCode] at h
  | (U, cs) :: rest, T, T', c, c', k, h, h' => by
    by_cases hT : (U == T) = true
    · obtain ⟨i, hi, hik⟩ := caseCode_head hT h
      by_cases hT' : (U == T') = true
      · obtain ⟨i', hi', hik'⟩ := caseCode_head hT' h'
        have hii : i = i' := by omega
        subst hii
        obtain ⟨_, hc⟩ := codeIn_spec hi
        obtain ⟨_, hc'⟩ := codeIn_spec hi'
        have e1 : U = T := by simpa using hT
        have e2 : U = T' := by simpa using hT'
        exact ⟨e1.symm.trans e2, hc.symm.trans hc'⟩
      · obtain ⟨j, hj, hjk⟩ := caseCode_tail hT' h'
        have := caseCode_nonneg hj
        have := codeIn_lt hi
        omega
    · obtain ⟨j, hj, hjk⟩ := caseCode_tail hT h
      by_cases hT' : (U == T') = true
      · obtain ⟨i', hi', hik'⟩ := caseCode_head hT' h'
        have := caseCode_nonneg hj
        have := codeIn_lt hi'
        omega
      · obtain ⟨j', hj', hjk'⟩ := caseCode_tail hT' h'
        have hjj : j = j' := by omega
        subst hjj
        exact caseCode_inj hj hj'

/-- THE CODE IS THE OFFSET OF THE TYPE PLUS THE PLACE OF THE CASE: for a type `T` after the types
`pre` (none of them named `T`), the case at place `i` of `T` has the code (the count of the cases of
`pre`) + `i`. -/
theorem caseCode_offset {T c : String} {cs : List String} {i : Nat} (hc : codeIn c cs = some i) :
    ∀ (pre post : EnumTable), (∀ e ∈ pre, e.1 ≠ T) →
      caseCode (pre ++ (T, cs) :: post) T c =
        some ((((pre.map (·.2.length)).sum : Nat) : Int) + ((i : Nat) : Int))
  | [], post, _ => by
    rw [List.nil_append, caseCode_cons, if_pos (by simp), hc]
    simp
  | (U, us) :: pre, post, hpre => by
    have hU : U ≠ T := hpre (U, us) List.mem_cons_self
    have ih := caseCode_offset hc pre post (fun e he => hpre e (List.mem_cons_of_mem _ he))
    rw [List.cons_append, caseCode_cons, if_neg (by simpa using hU), ih]
    simp only [Option.map, List.map_cons, List.sum_cons, Option.some.injEq]
    push_cast
    omega

/-- The enum types of a project, in the order of its files. -/
def enumTable (p : Project) : EnumTable := p.files.flatMap (·.enums)

/-- THE CASES AS CONSTS: each case of each enum type of a file is a `const` of that file with its
code. A case named like another declaration of its template is a clash (`findDecl`), as in the
checker ("ambiguous constructor", `src/check/declaration_registration.rs`). -/
def caseConsts (tbl : EnumTable) (f : File) : List (String × Term) :=
  f.enums.flatMap (fun e => e.2.filterMap (fun c => (caseCode tbl e.1 c).map (fun k => (c, .int k))))

/-- The project with its cases as consts. -/
def withCases (p : Project) : Project :=
  { p with files := p.files.map (fun f => { f with consts := f.consts ++ caseConsts (enumTable p) f }) }

/-- EACH CASE IS A CONST WITH ITS CODE in the file that declares its type. -/
theorem withCases_const {p : Project} {f : File} {T c : String} {cs : List String} {k : Int}
    (hf : f ∈ p.files) (hT : (T, cs) ∈ f.enums) (hc : c ∈ cs) (hk : caseCode (enumTable p) T c = some k) :
    ∃ g ∈ (withCases p).files, g.name = f.name ∧ (c, Term.int k) ∈ g.consts := by
  refine ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl, ?_⟩
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(T, cs), hT, ?_⟩)
  exact List.mem_filterMap.mpr ⟨c, hc, by simp [hk]⟩

/-! ## The values of a trace -/

/-- A leaf of a value of a trace: an integer, a Boolean, or a name (a case). -/
inductive Leaf where
  | int (v : Int)
  | bool (b : Bool)
  | str (s : String)
  deriving Repr, BEq, Inhabited

/-- THE SLOT OF A LEAF in a state of a kind: an integer in an `Int` state; a Boolean in a `Bool`
state; in an enum state the name of a case of THE STATE'S OWN TYPE. Any other leaf is no value of
the state: the trace is rejected. Not recursive. -/
def slotValue (tbl : EnumTable) : SKind → Leaf → Except String Int
  | .int, .int v => .ok v
  | .int, _ => .error "no integer"
  | .bool, .bool b => .ok (if b then 1 else 0)
  | .bool, _ => .error "no Boolean"
  | .enum T, .str c =>
    match caseCode tbl T c with
    | some k => .ok k
    | none => .error s!"no case of {T}"
  | .enum T, _ => .error s!"no case of {T}"

/-- What a leaf denotes in a state of a kind: the integer, the Boolean, or the code of the case
of the state's type. -/
def Leaf.denotes (tbl : EnumTable) : SKind → Leaf → Val → Prop
  | .int, .int v, w => w = .int v
  | .bool, .bool b, w => w = .bool b
  | .enum T, .str c, w => ∃ k, caseCode tbl T c = some k ∧ w = .int k
  | _, _, _ => False

/-- THE SLOT OF A LEAF DECODES TO THE VALUE THAT THE LEAF DENOTES. -/
theorem slotValue_sound {tbl : EnumTable} {k : SKind} {l : Leaf} {i : Int}
    (h : slotValue tbl k l = .ok i) : ∃ v, decodeVal k i = .ok v ∧ l.denotes tbl k v := by
  cases k with
  | int =>
    cases l with
    | int v =>
      simp only [slotValue, Except.ok.injEq] at h
      subst h
      exact ⟨.int v, rfl, rfl⟩
    | bool _ => cases h
    | str _ => cases h
  | bool =>
    cases l with
    | bool b =>
      simp only [slotValue] at h
      cases h
      cases b
      · exact ⟨.bool false, rfl, rfl⟩
      · exact ⟨.bool true, rfl, rfl⟩
    | int _ => cases h
    | str _ => cases h
  | enum T =>
    cases l with
    | str c =>
      simp only [slotValue] at h
      split at h
      · rename_i k hk
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨.int k, rfl, k, hk, rfl⟩
      · cases h
    | int _ => cases h
    | bool _ => cases h

/-- The kind of each place of a layout: the kind of the state that the place holds. -/
def layoutKinds (w : World) : Res (List SKind) := do
  let cs ← allCtxs w 64 (entryCtx w.proj)
  w.lay.mapM (fun slot =>
    match cs.find? (fun c => c.path == slot.1) with
    | some c => pure (kindIn c slot.2)
    | none => throw "refused: a state with no context")

end Talia.Ref
