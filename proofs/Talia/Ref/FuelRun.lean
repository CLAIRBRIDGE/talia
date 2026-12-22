import Talia.Ref.Fuel

namespace Talia.Ref

/-- The simultaneous induction invariant for the mutually recursive instance semantics. -/
structure FuelAt (w : World) (n m : Nat) : Prop where
  decls : ∀ c, (Talia.Ref.decls w n c).FuelRefines (Talia.Ref.decls w m c)
  child : ∀ c i idx, FuelRefines (Talia.Ref.child w n c i idx) (Talia.Ref.child w m c i idx)
  descend : ∀ c ip, FuelRefines (Talia.Ref.descend w n c ip) (Talia.Ref.descend w m c ip)
  curState : ∀ c x s, FuelRefines (Talia.Ref.curState w n c x s) (Talia.Ref.curState w m c x s)
  readName : ∀ c ip x primed s t,
    FuelRefines (Talia.Ref.readName w n c ip x primed s t) (Talia.Ref.readName w m c ip x primed s t)
  frame : ∀ c s, FuelRefines (Talia.Ref.frame w n c s) (Talia.Ref.frame w m c s)
  instFrame : ∀ c i s, FuelRefines (Talia.Ref.instFrame w n c i s) (Talia.Ref.instFrame w m c i s)
  reading : ∀ c sc tm, (Talia.Ref.reading w n c sc tm).FuelRefines (Talia.Ref.reading w m c sc tm)
  declared : ∀ c pr, (Talia.Ref.declared w n c pr).FuelRefines (Talia.Ref.declared w m c pr)
  exec : ∀ c sc body s p, FuelRefines (Talia.Ref.exec w n c sc body s p) (Talia.Ref.exec w m c sc body s p)
  stepMatches : ∀ c p s t,
    FuelRefines (Talia.Ref.stepMatches w n c p s t) (Talia.Ref.stepMatches w m c p s t)
  actionTest : ∀ c ip x args s t,
    FuelRefines (Talia.Ref.actionTest w n c ip x args s t) (Talia.Ref.actionTest w m c ip x args s t)
  callName : ∀ c ip x args s t,
    FuelRefines (Talia.Ref.callName w n c ip x args s t) (Talia.Ref.callName w m c ip x args s t)
  actionEnabled : ∀ c ip x args s,
    FuelRefines (Talia.Ref.actionEnabled w n c ip x args s) (Talia.Ref.actionEnabled w m c ip x args s)

/-- The first phase of `child`: bind the index before reading arguments. -/
def childScope (w : World) (n : Nat) (c : Ctx) (i : Inst) (idx : Option Int) : Res Scope :=
  match i.index, idx with
  | none, none => pure []
  | some (b, dom), some v => do
    let vs ← eval .scopeFirst (decls w n c) termFuel [] #[] #[] dom >>= asSet
    if vs.contains v then pure [(b, Val.int v)]
    else throw s!"fault: the index {v} is outside the index set of {i.name}"
  | none, some _ => throw s!"refused: {i.name} has no index"
  | some _, none => throw s!"refused: {i.name} is read with no index"

/-- The remaining phase of `child`, shared after the index has been checked. -/
def childAfter (w : World) (n : Nat) (c : Ctx) (i : Inst) (idx : Option Int)
    (sc : Scope) : Res Ctx := do
  let files := closure w.proj i.module
  if files.isEmpty then throw s!"refused: the module {i.module} is not in the project"
  let declared := files.flatMap (·.params)
  if i.args.any (fun a => !declared.contains a.1) then
    throw s!"refused: an argument of {i.name} is no param of its module"
  match w.proj.file? i.module with
  | some f =>
    if declared.any (fun x => !f.params.contains x) then
      throw "refused: a param of a file that the module of an instance loads (not built)"
  | none => pure ()
  let params ← i.args.mapM (fun a => do
    let v ← eval .scopeFirst (decls w n c) termFuel sc #[] #[] a.2 >>= asInt
    pure (a.1, v))
  pure (.mk (c.path ++ [(i.name, idx)]) files params (some c) sc i.maps)

/-- The argument evaluation phase preserves the order of the arguments and their failures. -/
theorem childParams_fuel {w : World} {n m : Nat} (h : FuelAt w n m) (c : Ctx) (sc : Scope) :
    ∀ args : List (String × Term),
      FuelRefines
        (args.mapM (fun a => do
          let v ← eval .scopeFirst (decls w n c) termFuel sc #[] #[] a.2 >>= asInt
          pure (a.1, v)))
        (args.mapM (fun a => do
          let v ← eval .scopeFirst (decls w m c) termFuel sc #[] #[] a.2 >>= asInt
          pure (a.1, v))) := by
  intro args
  apply FuelRefines.mapM
  intro a
  exact FuelRefines.bind
    (FuelRefines.bind
      (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc #[] #[] a.2)
      (fun _ => FuelRefines.refl _))
    (fun _ => FuelRefines.refl _)

/-- The non-evaluation checks in `childAfter` are independent of fuel. -/
theorem childAfter_fuel {w : World} {n m : Nat} (h : FuelAt w n m)
    (c : Ctx) (i : Inst) (idx : Option Int) (sc : Scope) :
    FuelRefines (childAfter w n c i idx sc) (childAfter w m c i idx sc) := by
  have hp : FuelRefines
      (do
        let params ← i.args.mapM (fun a => do
          let v ← eval .scopeFirst (decls w n c) termFuel sc #[] #[] a.2 >>= asInt
          pure (a.1, v))
        pure (Ctx.mk (c.path ++ [(i.name, idx)]) (closure w.proj i.module) params (some c) sc i.maps))
      (do
        let params ← i.args.mapM (fun a => do
          let v ← eval .scopeFirst (decls w m c) termFuel sc #[] #[] a.2 >>= asInt
          pure (a.1, v))
        pure (Ctx.mk (c.path ++ [(i.name, idx)]) (closure w.proj i.module) params (some c) sc i.maps)) :=
    FuelRefines.bind (childParams_fuel h c sc i.args) (fun _ => FuelRefines.refl _)
  cases hf : (closure w.proj i.module).isEmpty with
  | true =>
    simp only [childAfter, hf, ↓reduceIte, bind, Except.bind, FuelRefines]
    exact fun _ => trivial
  | false =>
    cases ha : i.args.any (fun a => !(((closure w.proj i.module).flatMap (·.params)).contains a.1)) with
    | true =>
      simp only [childAfter, hf, ha, Bool.false_eq_true, ↓reduceIte,
        pure, Except.pure, bind, Except.bind, FuelRefines]
      exact fun _ => trivial
    | false =>
      cases hm : w.proj.file? i.module with
      | none =>
        simpa only [childAfter, hf, ha, hm, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure, bind, Except.bind] using hp
      | some f =>
        cases hc : ((closure w.proj i.module).flatMap (·.params)).any
            (fun x => !f.params.contains x) with
        | true =>
          simp only [childAfter, hf, ha, hm, hc, Bool.false_eq_true,
            ↓reduceIte, pure, Except.pure, bind, Except.bind, FuelRefines]
          exact fun _ => trivial
        | false =>
          simpa only [childAfter, hf, ha, hm, hc, Bool.false_eq_true, ↓reduceIte,
            pure, Except.pure, bind, Except.bind] using hp

/-- A checked index is unchanged as name-evaluation fuel increases. -/
theorem childScope_fuel {w : World} {n m : Nat} (h : FuelAt w n m)
    (c : Ctx) (i : Inst) (idx : Option Int) :
    FuelRefines (childScope w n c i idx) (childScope w m c i idx) := by
  unfold childScope
  cases hi : i.index with
  | none =>
    cases idx <;> exact FuelRefines.refl _
  | some pair =>
    obtain ⟨binder, dom⟩ := pair
    cases idx with
    | none => exact FuelRefines.refl _
    | some v =>
      apply FuelRefines.bind
        (FuelRefines.bind
          (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) [] #[] #[] dom)
          (fun _ => FuelRefines.refl _))
      intro vs
      exact FuelRefines.refl _

theorem fuelAt (w : World) : ∀ n m, n ≤ m → FuelAt w n m := by
  intro n
  induction n with
  | zero =>
    intro m _
    have hn : FuelError "depth: the names are too deep" :=
      FuelError.depth (by simp [deepMsgs])
    have hi : FuelError "depth: the instances are too deep" :=
      FuelError.depth (by simp [deepMsgs])
    have hs : FuelError "depth: the statements are too deep" :=
      FuelError.depth (by simp [deepMsgs])
    have hf : FuelError "depth: a formula is too deep" :=
      FuelError.depth (by simp [deepMsgs])
    exact {
      decls := fun _ => {
        read := fun _ _ _ _ _ => FuelRefines.depth hn _
        test := fun _ _ _ _ _ => FuelRefines.depth hn _
        enabled := fun _ _ _ _ => FuelRefines.depth hn _ }
      child := fun _ _ _ => FuelRefines.depth hi _
      descend := fun _ _ => FuelRefines.depth hi _
      curState := fun _ _ _ => FuelRefines.depth hi _
      readName := fun _ _ _ _ _ _ => FuelRefines.depth hn _
      frame := fun _ _ => FuelRefines.depth hi _
      instFrame := fun _ _ _ => FuelRefines.depth hi _
      reading := fun _ _ _ _ _ _ => FuelRefines.depth hf _
      declared := fun _ _ _ _ _ => FuelRefines.depth hf _
      exec := fun _ _ _ _ _ => FuelRefines.depth hs _
      stepMatches := fun _ _ _ _ => FuelRefines.depth hi _
      actionTest := fun _ _ _ _ _ _ => FuelRefines.depth hn _
      callName := fun _ _ _ _ _ _ => FuelRefines.depth hn _
      actionEnabled := fun _ _ _ _ _ => FuelRefines.depth hn _ }
  | succ n ih =>
    intro m hnm
    cases m with
    | zero => omega
    | succ m =>
      have h := ih m (by omega)
      constructor
      · intro c
        constructor
        · exact h.readName c
        · exact h.callName c
        · intro ip x args s
          exact FuelRefines.bind (h.actionEnabled c ip x args s)
            (fun _ => FuelRefines.refl _)
      · intro c i idx
        have child_eq (k : Nat) :
            child w (k + 1) c i idx =
              (do let sc ← childScope w k c i idx; childAfter w k c i idx sc) := by
          cases hi : i.index with
          | none =>
            cases idx <;> simp only [child, childScope, childAfter, hi, pure, Except.pure, bind, Except.bind] <;> rfl
          | some pair =>
            obtain ⟨binder, dom⟩ := pair
            cases idx with
            | none =>
              simp only [child, childScope, hi, bind, Except.bind]
            | some v =>
              cases hv : (eval .scopeFirst (decls w k c) termFuel [] #[] #[] dom >>= asSet) with
              | error e =>
                simp only [bind, Except.bind] at hv
                simp only [child, childScope, hi, hv, bind, Except.bind]
              | ok vs =>
                simp only [bind, Except.bind] at hv
                cases hm : vs.contains v <;>
                  simp only [child, childScope, childAfter, hi, hv, hm, Bool.false_eq_true,
                    ↓reduceIte, pure, Except.pure, bind, Except.bind] <;> rfl
        rw [child_eq n, child_eq m]
        exact FuelRefines.bind (childScope_fuel h c i idx) (childAfter_fuel h c i idx)
      · intro c ip
        cases ip with
        | nil => exact FuelRefines.refl _
        | cons head rest =>
          simp only [descend]
          cases hc : c.find head.1 with
          | inst i =>
            try simp only []
            exact FuelRefines.bind (h.child c i head.2) (fun c' => h.descend c' rest)
          | state _ | const _ | param | action _ | fn _ | derived _ | prop _ | unread _ | none | clash =>
            try simp only []
            split
            · exact h.descend c rest
            · exact FuelRefines.refl _
      · intro c x s
        simp only [curState]
        cases hm : c.maps with
        | none => exact FuelRefines.refl _
        | some entries =>
          cases ho : c.owner with
          | none => exact FuelRefines.refl _
          | some owner =>
            cases he : entries.lookup x with
            | none =>
              try simp only [he]
              exact FuelRefines.refl _
            | some e =>
              try simp only [he]
              exact FuelRefines.bind
                (eval_fuel (h.decls owner) termFuel termFuel (Nat.le_refl _) c.mapScope s s e)
                (fun _ => FuelRefines.refl _)
      · intro c ip x primed s t
        cases ip with
        | nil =>
          simp only [readName]
          cases hc : c.find x with
          | state d =>
            try simp only []
            exact FuelRefines.bind (h.curState c x (if primed then t else s))
              (fun _ => FuelRefines.refl _)
          | const e =>
            try simp only []
            split
            · exact FuelRefines.refl _
            · exact eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) [] #[] #[] e
          | param =>
            try simp only []
            exact FuelRefines.refl _
          | prop pr =>
            try simp only []
            split
            · exact FuelRefines.refl _
            · cases pr.kind with
              | invariant =>
                exact FuelRefines.bind (h.declared c pr .framed s t) (fun _ => FuelRefines.refl _)
              | _ => exact FuelRefines.refl _
          | action a =>
            try simp only []
            split
            · exact FuelRefines.refl _
            · split
              · exact FuelRefines.bind (h.actionTest c [] x [] s t)
                  (fun _ => FuelRefines.refl _)
              · exact FuelRefines.refl _
          | derived e =>
            try simp only []
            exact eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) []
              (if primed then t else s) (if primed then t else s) e
          | fn _ | inst _ | unread _ | none | clash =>
            try simp only []
            exact FuelRefines.refl _
        | cons head rest =>
          simp only [readName]
          exact FuelRefines.bind (h.descend c (head :: rest))
            (fun c' => h.readName c' [] x primed s t)
      · intro c s
        simp only [frame]
        split
        · exact FuelRefines.refl _
        · exact FuelRefines.bind
            (FuelRefines.mapM (fun d => h.curState c d.name s) c.states) (fun _ =>
              FuelRefines.bind
                (FuelRefines.mapM (fun i => h.instFrame c i s) c.insts)
                (fun _ => FuelRefines.refl _))
      · intro c i s
        simp only [instFrame]
        cases hi : i.index with
        | none =>
          exact FuelRefines.bind (h.child c i none) (fun c' => h.frame c' s)
        | some pair =>
          obtain ⟨binder, dom⟩ := pair
          apply FuelRefines.bind
            (FuelRefines.bind
              (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) [] #[] #[] dom)
              (fun _ => FuelRefines.refl _))
          intro vs
          exact FuelRefines.bind
            (FuelRefines.mapM (fun v =>
              FuelRefines.bind (h.child c i (some v)) (fun c' => h.frame c' s)) vs)
            (fun _ => FuelRefines.refl _)
      · intro c sc tm
        have hwhole : ∀ e : Term,
            (RF.atom (frame w n c) (fun s t =>
              eval .scopeFirst (decls w n c) termFuel sc s t e >>= asBool)).FuelRefines
            (RF.atom (frame w m c) (fun s t =>
              eval .scopeFirst (decls w m c) termFuel sc s t e >>= asBool)) := by
          intro e
          exact RF.FuelRefines.atom (h.frame c) (fun s t =>
            FuelRefines.bind
              (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s t e)
              (fun _ => FuelRefines.refl _))
        have hstate : ∀ e : Term,
            (RF.st (fun s => eval .scopeFirst (decls w n c) termFuel sc s s e >>= asBool)).FuelRefines
            (RF.st (fun s => eval .scopeFirst (decls w m c) termFuel sc s s e >>= asBool)) := by
          intro e
          exact RF.FuelRefines.st (fun s => FuelRefines.bind
            (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s e)
            (fun _ => FuelRefines.refl _))
        cases tm with
        | un op a =>
          cases op with
          | not =>
            simp only [reading]
            split
            · exact hstate _
            · exact (h.reading c sc a).not
          | neg =>
            simp only [reading]
            split
            · exact hstate _
            ·
              split
              · exact RF.FuelRefines.refl _
              · exact hwhole _
        | bin op a b =>
          cases op with
          | and =>
            simp only [reading]
            split
            · exact hstate _
            · exact (h.reading c sc a).and (h.reading c sc b)
          | or =>
            simp only [reading]
            split
            · exact hstate _
            · exact (h.reading c sc a).or (h.reading c sc b)
          | imp =>
            simp only [reading]
            split
            · exact hstate _
            · exact (h.reading c sc a).not.or (h.reading c sc b)
          | iff =>
            simp only [reading]
            split
            · exact hstate _
            ·
              split
              · exact RF.FuelRefines.sides (h.reading c sc a) (h.reading c sc b) false
              · exact hwhole _
          | eq =>
            simp only [reading]
            split
            · exact hstate _
            ·
              split
              · exact RF.FuelRefines.sides (h.reading c sc a) (h.reading c sc b) false
              · exact hwhole _
          | ne =>
            simp only [reading]
            split
            · exact hstate _
            ·
              split
              · exact RF.FuelRefines.sides (h.reading c sc a) (h.reading c sc b) true
              · exact hwhole _
          | _ =>
            simp only [reading]
            split
            · exact hstate _
            ·
              split
              · exact RF.FuelRefines.refl _
              · exact hwhole _
        | ite cond a b =>
          simp only [reading]
          split
          · exact hstate _
          ·
            try simp only []
            split
            · split
              · exact hwhole _
              · exact RF.FuelRefines.refl _
            · split
              · exact RF.FuelRefines.refl _
              · apply RF.FuelRefines.bind
                · intro s
                  exact eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s cond
                · intro v
                  cases v with
                  | bool b' =>
                    cases b'
                    · exact h.reading c sc b
                    · exact h.reading c sc a
                  | int _ | set _ => exact RF.FuelRefines.refl _
        | letE x val body =>
          simp only [reading]
          split
          · exact hstate _
          ·
            try simp only []
            split
            · split
              · exact hwhole _
              · exact RF.FuelRefines.refl _
            · split
              · exact RF.FuelRefines.refl _
              · exact RF.FuelRefines.bind
                  (fun s => eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s val)
                  (fun v => h.reading c ((x, v) :: sc) body)
        | quant all x dom body =>
          simp only [reading]
          split
          · exact hstate _
          ·
            try simp only []
            split
            · split
              · exact hwhole _
              · exact RF.FuelRefines.refl _
            · split
              · exact RF.FuelRefines.refl _
              · have hdom : ∀ s, FuelRefines
                    (eval .scopeFirst (decls w n c) termFuel sc s s dom >>= asSet)
                    (eval .scopeFirst (decls w m c) termFuel sc s s dom >>= asSet) :=
                  fun s => FuelRefines.bind
                    (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s dom)
                    (fun _ => FuelRefines.refl _)
                cases all
                · exact RF.FuelRefines.any hdom (fun v => h.reading c ((x, .int v) :: sc) body)
                · exact RF.FuelRefines.all hdom (fun v => h.reading c ((x, .int v) :: sc) body)
        | ref path x primed =>
          cases primed with
          | false =>
            simp only [reading]
            split
            · exact hstate _
            · cases hp : lookupStatic w.proj c.files path x with
              | prop pr =>
                try simp only []
                have hinner (ip : IPath) :
                    (match descend w n c ip with
                      | .ok c' => declared w n c' pr
                      | .error e => .refuse e).FuelRefines
                    (match descend w m c ip with
                      | .ok c' => declared w m c' pr
                      | .error e => .refuse e) := by
                  have hd := h.descend c ip
                  cases hn : descend w n c ip with
                  | ok c' =>
                    rw [hn] at hd
                    have hm : descend w m c ip = .ok c' := hd
                    simp only [hm]
                    exact h.declared c' pr
                  | error e =>
                    rw [hn] at hd
                    by_cases he : FuelError e
                    · intro mode s t
                      exact FuelRefines.depth (FuelError.refused he) _
                    · have hm : descend w m c ip = .error e := hd he
                      simp only [hm]
                      exact RF.FuelRefines.refl _
                have hr := resolvePath_fuel (h.decls c) sc #[] #[] path
                cases hn : resolvePath .scopeFirst (decls w n c) sc #[] #[] path with
                | ok ip =>
                  rw [hn] at hr
                  have hm : resolvePath .scopeFirst (decls w m c) sc #[] #[] path = .ok ip := hr
                  simp only [hm]
                  exact hinner ip
                | error e =>
                  rw [hn] at hr
                  by_cases he : FuelError e
                  · intro mode s t
                    exact FuelRefines.depth (FuelError.refused he) _
                  · have hm : resolvePath .scopeFirst (decls w m c) sc #[] #[] path = .error e := hr he
                    simp only [hm]
                    exact RF.FuelRefines.refl _
              | state _ | const _ | param | action _ | fn _ | derived _ | inst _ | unread _ | none | clash =>
                try simp only []
                exact hwhole _
          | true =>
            simp only [reading]
            split
            · exact hstate _
            · split
              · exact RF.FuelRefines.refl _
              · exact hwhole _
        | call _ _ _ =>
          simp only [reading]
          split
          · exact hstate _
          ·
            try simp only []
            exact hwhole _
        | int _ | bool _ | enabled _ _ _ | range _ _ | setNil | setCons _ _ | refuse _ | unreachable _ =>
          simp only [reading]
          split
          · exact hstate _
          ·
            try simp only []
            split
            · exact RF.FuelRefines.refl _
            · exact hwhole _
      · intro c pr
        simp only [declared]
        split
        · split
          · exact (RF.FuelRefines.atom (h.frame c) (fun _ _ => FuelRefines.refl _)).or
              (h.reading c [] pr.body)
          · exact RF.FuelRefines.atom (h.frame c)
              (fun s t => h.reading c [] pr.body .framed s t)
        · exact h.reading c [] pr.body
      · intro c sc body s p
        cases body with
        | nil => exact FuelRefines.refl _
        | cons st rest =>
          simp only [exec]
          split
          · exact FuelRefines.refl _
          · cases st with
            | require e =>
              apply FuelRefines.bind
                (FuelRefines.bind
                  (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s e)
                  (fun _ => FuelRefines.refl _))
              intro b
              cases b
              · exact FuelRefines.refl _
              · exact h.exec c sc rest s p
            | assert name e =>
              apply FuelRefines.bind
                (FuelRefines.bind
                  (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s e)
                  (fun _ => FuelRefines.refl _))
              intro b
              exact h.exec c sc rest s { p with events := (fullName c.path name, b) :: p.events }
            | letS x e =>
              exact FuelRefines.bind
                (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s e)
                (fun v => h.exec c ((x, v) :: sc) rest s p)
            | next ws =>
              apply FuelRefines.bind
              · apply FuelRefines.mapM
                intro wr
                cases hw : c.find wr.1 with
                | state d =>
                  simp only [pure, Except.pure, bind, Except.bind]
                  exact FuelRefines.bind
                    (FuelRefines.bind
                      (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s wr.2)
                      (fun _ => FuelRefines.refl _))
                    (fun _ => FuelRefines.refl _)
                | const _ | param | action _ | fn _ | derived _ | prop _ | inst _ | unread _ | none | clash =>
                  exact FuelRefines.refl _
              · intro vals
                exact h.exec c sc rest s { p with writes := p.writes ++ vals }
            | call path a args =>
              apply FuelRefines.bind (resolvePath_fuel (h.decls c) sc s s path)
              intro ip
              apply FuelRefines.bind (atomsInt_fuel (h.decls c) sc s s args)
              intro argv
              apply FuelRefines.bind (h.descend c ip)
              intro c'
              cases hc : c'.find a with
              | action act =>
                try simp only []
                split
                · exact FuelRefines.refl _
                · simp only [pure, Except.pure, bind, Except.bind]
                  apply FuelRefines.bind
                    (h.exec c' (act.params.zip (argv.map Val.int)) act.body s
                      { p with labels := p.labels ++ [(c'.path, a, argv)] })
                  intro ps
                  exact FuelRefines.bind
                    (FuelRefines.mapM (fun q => h.exec c sc rest s q) ps)
                    (fun _ => FuelRefines.refl _)
              | state _ | const _ | param | fn _ | derived _ | prop _ | inst _ | unread _ | none | clash =>
                try simp only []
                exact FuelRefines.refl _
            | choose alts =>
              apply FuelRefines.bind (FuelRefines.mapM (fun alt => h.exec c sc [alt] s p) alts)
              intro pss
              exact FuelRefines.bind
                (FuelRefines.mapM (fun q => h.exec c sc rest s q) pss.flatten)
                (fun _ => FuelRefines.refl _)
            | chooseIn x dom body =>
              apply FuelRefines.bind
                (FuelRefines.bind
                  (eval_fuel (h.decls c) termFuel termFuel (Nat.le_refl _) sc s s dom)
                  (fun _ => FuelRefines.refl _))
              intro vs
              apply FuelRefines.bind
                (FuelRefines.mapM (fun v => h.exec c ((x, .int v) :: sc) body s p) vs)
              intro pss
              exact FuelRefines.bind
                (FuelRefines.mapM (fun q => h.exec c sc rest s q) pss.flatten)
                (fun _ => FuelRefines.refl _)
            | refuse _ => exact FuelRefines.refl _
      · intro c p s t
        simp only [stepMatches]
        split
        · split
          · exact FuelRefines.refl _
          · apply FuelRefines.allM
            intro d
            apply FuelRefines.bind (h.curState c d.name t)
            intro after
            cases p.writes.find? (fun wr => wr.2.1 == d.name) with
            | some wr => exact FuelRefines.refl _
            | none =>
              exact FuelRefines.bind (h.curState c d.name s) (fun _ => FuelRefines.refl _)
        · exact FuelRefines.refl _
      · intro c ip x args s t
        simp only [actionTest]
        apply FuelRefines.bind (h.descend c ip)
        intro c'
        cases hc : c'.find x with
        | action act =>
          try simp only []
          split
          · exact FuelRefines.refl _
          · simp only [pure, Except.pure, bind, Except.bind]
            apply FuelRefines.bind (h.exec c' (act.params.zip (args.map Val.int)) act.body s {})
            intro ps
            exact FuelRefines.anyM (fun p => h.stepMatches c' p s t) (ps.filter (·.alive))
        | state _ | const _ | param | fn _ | derived _ | prop _ | inst _ | unread _ | none | clash =>
          try simp only []
          exact FuelRefines.refl _
      · intro c ip x args s t
        simp only [callName]
        apply FuelRefines.bind (h.descend c ip)
        intro c'
        cases hc : c'.find x with
        | fn f =>
          try simp only []
          split
          · exact FuelRefines.refl _
          · simp only [pure, Except.pure, bind, Except.bind]
            exact eval_fuel (h.decls c') termFuel termFuel (Nat.le_refl _)
              (f.params.zip (args.map Val.int)) s t f.body
        | none =>
          try simp only []
          exact FuelRefines.refl _
        | state _ | const _ | param | action _ | derived _ | prop _ | inst _ | unread _ | clash =>
          try simp only []
          exact FuelRefines.bind (h.actionTest c ip x args s t) (fun _ => FuelRefines.refl _)
      · intro c ip x args s
        simp only [actionEnabled]
        apply FuelRefines.bind (h.descend c ip)
        intro c'
        split
        · exact FuelRefines.refl _
        · simp only [pure, Except.pure, bind, Except.bind]
          cases hc : c'.find x with
          | action act =>
            try simp only []
            split
            · exact FuelRefines.refl _
            · exact FuelRefines.bind
                (h.exec c' (act.params.zip (args.map Val.int)) act.body s {})
                (fun _ => FuelRefines.refl _)
          | state _ | const _ | param | fn _ | derived _ | prop _ | inst _ | unread _ | none | clash =>
            try simp only []
            exact FuelRefines.refl _

theorem decls_fuel (w : World) (c : Ctx) {n m : Nat} (hnm : n ≤ m) :
    (decls w n c).FuelRefines (decls w m c) :=
  (fuelAt w n m hnm).decls c

theorem exec_fuel (w : World) (c : Ctx) (sc : Scope) (body : List Stmt) (s : St) (p : Part)
    {n m : Nat} (hnm : n ≤ m) : FuelRefines (exec w n c sc body s p) (exec w m c sc body s p) :=
  (fuelAt w n m hnm).exec c sc body s p

theorem exec_fuel_ok (w : World) (c : Ctx) (sc : Scope) (body : List Stmt) (s : St) (p : Part)
    {n m : Nat} (hnm : n ≤ m) {ps : List Part} (h : exec w n c sc body s p = .ok ps) :
    exec w m c sc body s p = .ok ps := by
  have hf := exec_fuel w c sc body s p hnm
  rw [h] at hf
  exact hf

theorem exec_fuel_error (w : World) (c : Ctx) (sc : Scope) (body : List Stmt) (s : St) (p : Part)
    {n m : Nat} (hnm : n ≤ m) {e : String} (he : ¬ FuelError e)
    (h : exec w n c sc body s p = .error e) :
    exec w m c sc body s p = .error e := by
  have hf := exec_fuel w c sc body s p hnm
  rw [h] at hf
  exact hf he

theorem exec_fuel_fault (w : World) (c : Ctx) (sc : Scope) (body : List Stmt) (s : St) (p : Part)
    {n m : Nat} (hnm : n ≤ m) {msg : String}
    (h : exec w n c sc body s p = .error s!"fault: {msg}") :
    exec w m c sc body s p = .error s!"fault: {msg}" :=
  exec_fuel_error w c sc body s p hnm (fault_not_fuel msg) h

end Talia.Ref
