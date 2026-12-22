# LoopInvariance port notes

Nothing is left uncovered. These are the deliberate differences in form.

- Layout: MCBinarySearch and MCQuicksort are independent models with their own state, `Init` and `Next`, and a Talia model has one `init` and one `step`. `model.tal` ports MCBinarySearch (with BinarySearch.tla), and `quicksort.tal` is a second entry file for MCQuicksort (with Quicksort.tla). Validate and check each as its own entry. SumSequence.tla has no cfg and is not ported.
- Both are ported from the generated translation (BinarySearch.tla lines 29-70, Quicksort.tla `BEGIN TRANSLATION` section), not the PlusCal text. The port skips the THEOREM and LEMMA proofs.
- `Seq <- LimitedSeq` (both cfgs, line 4): `LimitedSeq(S)` is `list.bounded(values, max_seq_len)` restricted to length at least 1, so the empty sequence is excluded, as upstream.
- `(low + high) \div 2` (BinarySearch.tla line 44): Talia has no integer division, so `div2(n)` picks the `m` with `2m <= n < 2m + 2`. The sum is always at least 2 there.
- `PermsOf(s)` (Quicksort.tla, `Automorphisms` and `**`): the automorphisms of `1..Len(s)` are its permutations, so `perms_of` maps `list.permutations(1..Len(s))` over `s`. The set of results is the same.
- `DomainPartitions` (Quicksort.tla) is only used as `UV \in DomainPartitions`, so it is written as the membership predicate `in_domain_partitions` with the same conjuncts instead of materialising `SUBSET SUBSET (1..Len(seq0))`.
- `1..Len(seq) \ UNION U` in `UV`: `..` binds tighter than `\` in TLA+ and looser than `-` in Talia, so it is written `(1..seq.size) - big_union(u)`.
- `WF_vars(Next)` is `fair next_step`, where `next_step` is the group `a \/ Terminating`.

## TLC runs of the originals

The original TLC runs need `TLAPS.tla` from tlaplus/tlapm on the classpath.
Quicksort also needs the proof-library imports, including SequenceTheorems.
`talia check --engine parity` gives 27,953 BinarySearch states and 4,548 Quicksort states, and TLC and native agree on both counts. The check of the original upstream models with TLC was not rerun.
