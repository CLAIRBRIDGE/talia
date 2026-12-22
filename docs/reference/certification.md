# Certification

Talia offers two independent Lean checks. Use `--certify-translation` with `talia compile` or
`talia check` to verify that the compiler preserves the model's step relation. Use
`talia check --certify` to verify a finite trace against the model.

Translation certification requires the entire model to fit the subset below. Without
`--certify-translation`, both commands support a wider language and ordinary use requires no
Lean installation.

## Certified subset

A model qualifies for translation certification only if it consists of the following
declarations.

- one or more scalar state variables whose values are Boolean or mathematical
  integer values;
- literal Boolean/integer initialization for every state variable;
- one direct `step` containing one `next` block;
- each right-hand side in `next` as a Boolean/integer literal or a read of a
  declared scalar variable in the incoming state (any omitted variable keeps its
  value); and
- exactly one spec, with no `fair` or `strong fair` clause (a model without a
  `spec` gets the implied `spec main {}`, which counts as that one spec).

The subset includes negative integer literals and integers above the maximum `i64` value. The whole
combined model must fit this subset, because certification never skips declarations or
certifies only part of a larger model. If any construct falls outside the subset, Talia reports
every occurrence with its source span and exits with code 2.

A model that qualifies:

```talia
# Two scalar states, literal init, one step with one next block.
state ready: Bool
state level: Int

init {
  ready = False
  level = 0
}

step {
  next {
    ready' = True
    level' = 1
  }
}
```

The same model with `state level: Set(Int)` (and set values) does not qualify. Talia lists each
construct outside the subset and exits 2:

```text
certification requires the scalar-update subset; found 3 unsupported constructs:
  cert_bad.tal:3:14: non-scalar state type `Set(Int)`
  cert_bad.tal:7:11: set-library call `set.of`
  cert_bad.tal:13:14: set-library call `set.of`
```

To certify the translation:

```sh
talia compile --certify-translation --out build model.tal   # writes build/certificate/ on success
talia check --certify-translation model.tal                  # the same gate, then the checks
```

## What Lean proves

Lean compares two descriptions of a step. The source plan represents the scalar assignments in
`next { }`. The target intermediate representation (IR) supplies the TLA+ `Next` that the
compiler prints. Lean proves that both descriptions allow exactly the same pairs of before and
after states. See [Manifest and trusted boundary](#manifest-and-trusted-boundary) for the stages
outside this proof.

<!-- figure:CertificationPipelineFigure -->

The compiler builds the source plan once. It uses shared scalar rules written in ISLE, a
rewrite-rule language, to produce the JSON target IR checked by Lean 4.24.0. Certified `compile`
prints `Next` directly from that IR without a second conversion for the proof.

If certification fails, `compile` does not create its output directory. The `check` command
requires certification to succeed before starting a checking engine.

The proof covers only the translation step. It leaves initialization, the execution-spec and
stuttering wrappers, typing for arbitrary states, TLA+ printing, TLC and native exploration outside
its scope. You still have to check that the model describes the intended system.

## Manifest and trusted boundary

Certified compilation records the proof scope, full Lean version and packet hash in
`certificate/manifest.json`. The manifest also includes hashes of all three proof sources, every
authored source and each published TLA+ file, configuration and main manifest.

The proof starts with the scalar plan and ends with the target IR. You still rely on Talia to
parse and check the model, extract the scalar source IR from the checked AST and print TLA+. On
the Lean side, you rely on the standard JSON decoder, the typed quotation bridge and the pinned
kernel and toolchain.

If you run TLC on the generated files, the certificate gives no independent check of TLC's
verdict.

## Trace certificate (`talia check --certify`)

Trace certification starts with a report. With `--certify`, Talia passes each counterexample or
witness trace to the Lean checker `talia-ref` for comparison with the model files.

```sh
talia check --certify model.tal   # the text report ends with a block "Lean certificate (...)"
```

### Proved

An `accepted` trace has the following guarantees.

1. `talia-ref` read your model files from disk and the report file Talia wrote.
2. A proved theorem (`checkClaim_sound`) establishes that those states form a valid path in the
   Lean reference reading of your model under the job's spec and scenario. The path starts at an
   initial state, takes valid model steps with no pre-final state stopped by an action constraint,
   and ends in the claimed condition, one of:
   - an invariant violation;
   - a `reach` target;
   - a state-changing step-invariant violation;
   - a deadlock without `allow Deadlock`;
   - a failing `assert` step from the last state or the state before it.

### Rests on tested code

These parts are tested, not proved:

- the `.tal` file reader;
- the report reader: JSON parsing, rebuilding each state from `changes`, Boolean and enum state
  values, and removing a symbolic Z3 `stutter` step;
- Talia's matching of the checker's answer to the job.

Tests check that the readers reconstruct the states Talia printed. Even an accepted trace leaves the
correctness of Talia's verdict unproved.

### Not covered

`--certify` does not check lasso traces, traces from a `.tla` entry, `Holds` results, trace action
names, or the TLA+ importer's translation.

### Running talia-ref independently

A faulty `talia-ref` could print "accepted" without Talia detecting the mistake. Talia prints
the checker's path and SHA-256 hash so you can identify the executable. To repeat the check
independently, build `talia-ref` and run it directly on a `--json` report.

```sh
export TALIA_REF_BIN="$(bash scripts/lean/build_talia_ref.sh)"
"$TALIA_REF_BIN" --trace MODEL.tal REPORT.json
```

### Checker outcomes

Each trace with a `Counterexample`, `Witness`, `Deadlock`, or `NotInductive`
result gets one `talia-ref` outcome:

| Outcome | Effect on job and exit code |
| --- | --- |
| `accepted` | The job's result stays unchanged. |
| `rejected` | Talia treats a rejection as its own fault, so the job becomes `ToolError` and exits `1`. |
| `not checked` | The report includes the exclusion class. The job's result and exit code stay unchanged. |
| `error` | The job's result stays and the run exits `1`. See below. |

`talia-ref` also returns `error` in two cases:

- A model file differs from the report's `sources` record: other files, or a file that changed
  during the run. This is a checker error and not a fault of Talia.
- Replay hits a runtime evaluation fault, such as an absent map key. `talia-ref` never treats that
  fault as a deadlock.

See [`talia check`](cli.md#check) for `--certify` and
[JSON formats](report-format.md#certificate) for the `certificate` field.
