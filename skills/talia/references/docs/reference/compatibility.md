# Compatibility policy

Talia is in beta. The language and command line may change before 1.0.
Talia 0.7 uses version `0.7.0` and the Git tag `v0.7.0`. Beta describes the maturity
of the software. The version has no prerelease suffix.

Talia adopted this semantic versioning policy on 2026-10-27. The guarantees take effect
in stages.

1. Patch releases in `0.7.x` keep the language syntax and semantics fixed. During beta the
   CLI, report formats and other public interfaces may change. The changelog lists every
   breaking change and explains how to migrate. [Beta archives](install.md) are unsigned.
2. At `1.0.0-rc.1`, the language, CLI and report formats freeze. From the first release candidate until
   1.0, only a defect fix can justify a breaking change. The changelog and migration notes must
   describe it.
3. At `1.0.0`, the full contract applies and the release is signed.

After 1.0, minor releases can add compatible features. Breaking changes require a major release.

## Summary

From the first release candidate onward, classify a change by the interface it affects. The
pre-1.0 exception for defect fixes still applies.

| Surface | Minor (add) | Major (break) |
| --- | --- | --- |
| Source language | New syntax, types, annotations or diagnostics that keep the meaning of valid models | Remove syntax, make valid source invalid, change its meaning or its jobs and outcomes |
| CLI commands and flags | A new optional command or flag | Remove or rename one, change a default so a command does different work, reassign an exit code |
| `talia-check-v1` JSON | A new optional field | Remove or rename a field, change its type, nullability or meaning, add a value to an enum that consumers must interpret exhaustively (or a new discriminator) |
| `talia-serve-v1` protocol | A new optional field | Remove v1 support, or switch existing clients without opt-in. An incompatible endpoint or event needs a new protocol identifier. |
| Compiler artifacts | A new optional manifest field | Drop the old artifact format. Removing or renaming a file or field, changing a type or meaning, or changing source coordinates needs a new artifact format. |
| Release archives | New archive members or optional manifest fields | Remove the old layout. Renaming the archive, root or binary, removing required members, or changing checksum or member meaning needs a new release-manifest discriminator. |
| Platforms and tools | A new target; a new pinned TLC, Lean or Apalache version (at least minor, and it requires conformance evidence plus a changelog entry) | Raise a minimum OS, libc, CRT or Java version, or remove a target, after that baseline has been approved and published |

Three examples:

- A new CLI flag, such as a new `--disable-opt` name: minor.
- A change of the default engine of `talia check` after 1.0: major.
- A new optional field in `talia-check-v1`: minor.

The stable exit classes:

| Code | Class |
| --- | --- |
| `0` | The requested outcomes were successful. |
| `1` | The command completed, and a model, check or format outcome differs. |
| `2` | A usage, source, setup, I/O, or tool-start failure. |
| `130` | `talia check` was interrupted with Ctrl-C. |

## Compatibility surfaces

### Source language

The language contract covers accepted `.tal` syntax, name resolution, type rules, checking
semantics and the meaning of existing operators and annotations.

Removing syntax, invalidating a previously valid model or changing its meaning, checking jobs or
outcomes requires a major release. A minor release may add syntax, types, annotations or
diagnostics if existing valid models keep their meaning.

A narrow, documented correction to behavior that contradicts the published language reference
can ship as a patch. If users could reasonably depend on either behavior, treat the correction
as breaking.

### CLI commands and flags

Documented command names, flag names, defaults, argument meanings, and exit-code
classes are public. Removing or renaming one, changing a default so that a
command does different work, or reassigning an exit code requires a major release.
Adding an optional command or flag is minor. Human-readable wording, whitespace,
progress messages, and diagnostic phrasing are not stable for machines, so automation
must use a versioned JSON format.

Talia must settle on the default value of `--engine` for `talia check` before 1.0. Changing that
default (currently `native`) after 1.0 requires a major release.

The stable exit classes are 0 for successful requested outcomes, 1 for a
completed command whose model/check/format outcome differs, 2 for usage,
source, setup, I/O, or tool-start failure, and 130 when `talia check` is
interrupted with Ctrl-C. Splitting an exit class or assigning a different exit code to an existing
condition breaks compatibility.

### `talia-check-v1` JSON

The format discriminator, selection object, job fields, source spans, trace
shape, warning shape, outcome strings, and nullability documented in
[the JSON formats reference](report-format.md#talia-check-v1-json) form one contract. Consumers
must ignore unknown object fields. Adding an optional field is minor. Removing
or renaming a field, changing its type/nullability/meaning, or adding a value to
an enum that consumers must exhaustively interpret requires either a major
Talia release or a new discriminator.

A minor release may add `talia-check-v2` alongside v1 while continuing to emit
v1 by default or through an explicit selection. Removing v1 or changing the
default to an incompatible schema is major.

### `talia-serve-v1` JSON and HTTP/SSE protocol

The protocol header, endpoint paths and methods, status meanings, SSE event
names, request shapes, and response payloads documented in
`src/serve/PROTOCOL.md` are public. A minor release may add optional fields to the workbench
protocol.
Changing an endpoint or event incompatibly requires a new protocol identifier.
Removing v1 support or switching existing clients without opt-in is major.

### Compiler artifacts

The compile output file roles, source spans, job metadata, and `manifest.json`
with numeric `format: 1` are public for tools that consume a build directory.

- Adding an optional manifest field is minor.
- A new artifact format is required to remove or rename a file or field, to change a field's type
  or meaning, or to change source-coordinate conventions.
- Dropping the old artifact format requires a major release.

Generated `.tla` and `.cfg` bytes, identifiers, ordering, and formatting are not
stable APIs. Their semantics, declared jobs, source mapping, and ability to run
with the pinned checker are stable. Consumers that need structure should read
the manifest instead of parsing generated text.

Release archives use `talia-<version>-<target-triple>.tar.gz`. `SHA256SUMS` and
`talia-release-manifest-v1` are public release metadata.

- Adding archive members or optional manifest fields is minor.
- A new release-manifest discriminator is required to rename the archive, root or binary, to
  remove required members, or to change checksum or member semantics.
- Removing support for the old archive layout requires a major release.

### Native checks and external tools

- Changing a pinned TLC, Lean, or Apalache version is at least minor and requires conformance
  evidence plus a changelog entry.
- Raising a minimum OS, libc, CRT, or Java version or removing a release target is major after
  that baseline has been approved and published.
- Adding a target is minor.

## Deprecation and release notes

Where practical, a feature slated for removal remains available for one minor
release with a diagnostic and migration path. The notes of every release list additions,
deprecations, bug corrections with visible semantic effects, schema changes,
toolchain changes, and platform changes. Security fixes may shorten the
deprecation window, but the compatibility impact must still be explicit.
