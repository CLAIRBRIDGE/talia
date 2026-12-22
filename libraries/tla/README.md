# TLA+ module text shipped with talia

`talia import` and `talia check Spec.tla` read these modules when a spec
extends or instances one of them and neither the folder of the spec nor
`TALIA_TLA_LIBRARY` holds a file of that name. The
files are unchanged copies: no line is added, removed or edited.

## community/

From TLA+ CommunityModules (https://github.com/tlaplus/CommunityModules),
release archive `CommunityModules-deps-202610131629.jar` (built 2026-10-13
16:29 UTC). The archive records no commit. Each `.tla` file here is
byte-equal to the file of the same name in that archive.

License: MIT, `community/LICENSE` ("Copyright (c) 2019 TLA+"), the `LICENSE`
file of the same archive. It is byte-equal to `libraries/LICENSE.CommunityModules`.
No file has its own license header.

Files: BagsExt, Bitwise, CSV, DyadicRationals, FiniteSetsExt,
FiniteSetsExtTheorems, Folds, FoldsTheorems, FunctionTheorems, Functions,
GraphTheorems, Graphs, IOUtils, Json, Relation, SequencesExt,
SequencesExtTheorems, SVG, UndirectedGraphs, VectorClocks.

`SVG.tla`, `IOUtils.tla`, `Json.tla` and `CSV.tla` are stubs of operators that
TLC computes in Java. The importer reads them only for the names of their
operators: a definition that uses one of them and that nothing the import
checks reaches is left out with a note; a reached use is refused
(`src/tla_input/java_out.rs`), except `CSVWrite`, `JsonSerialize` and
`ndJsonSerialize` as a line of an action.

## standard/

`Bags.tla`, a standard module of the TLA+ tools, from
`tla2sany/StandardModules/Bags.tla` in `tla2tools-1.7.4.jar` (TLC2 Version
2.19 of 08 August 2024, the TLC that talia pins). BagsExt extends it.

License: MIT, `standard/LICENSE` ("Copyright (c) 2019 Microsoft Research"),
the `License.txt` of the same jar. The file has no license header.

`Randomization.tla`, from `tla2sany/StandardModules/Randomization.tla` of the
same jar, unchanged: stubs of operators that TLC computes in Java. The
importer reads it only for the names of its operators, as SVG and IOUtils
above; the judge's TLC uses its own copy.

## reference-5a47802/

Ten standard modules of the TLA+ tools: Bags, FiniteSets, Integers, Naturals,
Randomization, RealTime, Reals, Sequences, TLC and Toolbox. The importer's
parser checks read them as the reference text for the operator names, arities
and levels of the standard modules (`src/tla_input/semantic/profile.rs`), and
the binary embeds them. `SHA256SUMS` in the folder holds the checksum of each
file, and a test compares them.

Source: the TLA+ tools at revision `5a47802` (the revision that TLC 1.7.4
prints: "TLC2 Version 2.19 of 08 August 2024 (rev: 5a47802)"), folder
`StandardModules`. Checked on 2026-11-17 against `tla2tools-1.7.4.jar` (sha256
`936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`; TLC prints
"Version 2.19 of 08 August 2024"), path `tla2sany/StandardModules/` in the jar,
file by file with sha256: all ten files are byte-equal to the copies in the
jar. Not compared with the tools repository at revision `5a47802`.

License: MIT, `reference-5a47802/LICENSE` ("Copyright (c) 2019 Microsoft
Research"), byte-equal to `standard/LICENSE`, which the release archive
already carries (`scripts/release/build_release.ts`).

## Not here

- Modules whose meaning exists only as Java code in TLC: Json, CSV, TLCExt
  (and TLCGet, TLCSet of the module TLC). The importer refuses them.
- Proof modules of TLAPS (tlaplus/tlapm): TLAPS, NaturalsInduction,
  WellFoundedInduction, FiniteSetTheorems, SequenceTheorems. A user gives them
  through `TALIA_TLA_LIBRARY`.

## The recognition table

A call of an operator of these modules can become a native Talia form.
Only FiniteSetsExt `Max` and `Min` change speed only:
`--disable-opt tla-community-table` imports them from this text. Every other
row is the translation of its operator, because the text path refuses that
operator in some use; the switch does not turn it off.
