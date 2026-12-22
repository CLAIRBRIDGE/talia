# locks_auxiliary_vars port notes

Entries: `lock.tal` (Lock.cfg), `lock_hs.tal` (LockHS.cfg), `peterson.tal` (Peterson.cfg).
`peterson_core.tal` is the module Peterson without its refinement of Lock.

## Deliberate differences (structure only, not meaning)

1. `lock_hs.tal` repeats the Lock declarations (pc, lock, l0, l1, cs, l2, TypeOK, LockInv)
   instead of loading them (LockHS.tla line 24, `EXTENDS Lock`). Names of a `use`d file that
   are read in the `maps` of an instance fail (`unknown name lock_defs.proc_set` when the
   instantiated module is another file), so the state must be declared in the entry file.
2. Peterson is split into `peterson_core.tal` (Peterson.tla lines 33-85) and `peterson.tal`
   (adds `L == INSTANCE Lock`, Peterson.tla lines 108-112). A mapped instance of a module that
   itself contains a mapped instance fails (`a fn cannot read the state after the step; prime
   the call instead: peterson_abs.l.l0(self)'`), and LockHS needs Peterson as a mapped instance
   (`P == INSTANCE Peterson`, LockHS.tla lines 140-144). TypeOK and Inv are public derived values
   in the core, since a property of an instance cannot be named from outside.
3. The stuttering variable `s` (Stuttering.tla `top == [top |-> "top"]`) is `Stutter?`, with
   `top` as `None` and the record as `Some(Stutter(...))`. `PostStutter` and `NoStutter` are
   inlined in `l1_hs` and the `*_hs` actions. The `l1` writes are not an update because an
   update cannot hold `require`. Guards of l1 are repeated in `l1_hs`.
4. `CASE` in `pc_translation` (Peterson.tla lines 98-101) ends in `else "l2"` for "a4". The
   TLA+ CASE has no OTHER arm, but the four arms cover every reachable label.
5. A binder named `p` in a `maps` expression clashed with an internal binder
   (`duplicate local binding p`), so Peterson's mapping binders are named `q`.
6. `TypeOK`'s `c \in [ProcSet -> BOOLEAN]` is kept as `c[p] in {False, True}` (always true by type).
7. The empty `scenario x {}` stands for a cfg without CONSTANTS.

## Not ported

Proof modules and statements (TLAPS, NaturalsInduction, THEOREM/LEMMA), and the Stuttering
operators that no .cfg reaches (PreStutter, MayPostStutter, MayPreStutter,
StutterConstantCondition, AltStutterConstantCondition).
