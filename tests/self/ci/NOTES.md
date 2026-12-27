# CI and release self-models

These models verify Talia's GitHub Actions CI routing and public release/deploy
sequencing with the native checker (`talia check`).

## `gha_ci.tal`

Models the interaction between `scripts/ci/classify.ts`, `scripts/ci/plan.ts`,
`scripts/ci/checks.ts`, `scripts/ci/result.ts`, and `.github/workflows/ci.yml`
across all combinations of trigger event, repository visibility, runner mode,
provenance receipt availability, and up to two changed file categories.

Properties checked:

- Every step that invokes `just` has Just installed in that job (`never_missing_just`).
- `workbench` always runs after `fast` builds `talia.wasm` (`workbench_has_wasm`).
- Static and text-only changes stay on free GitHub-hosted runners (`static_uses_free_github`),
  and the private VM never runs on PRs or public repositories (`no_vm_on_pr_or_public`).
- Fork PRs can never pass provenance receipt verification (`no_receipt_on_fork`).
- README prose/table/URL-only PRs take the ultralight route without `fast`, `site`,
  or the full `ci_scripts` suite (`readme_prose_is_ultralight`); docs prose-only PRs
  use only the free `site` job (`docs_prose_uses_free_site`).
- Standalone deploy workflow edits never schedule `platforms`, `glibc-floor`, `fast`,
  or `linux-checked` (`deploy_wf_never_runs_platforms_or_glibc`).
- Non-engine, non-wasm, non-serve-UI changes skip the wasm build (`no_wasm_waste_when_not_needed`);
  non-Rust changes skip `fmt` and `clippy` (`no_clippy_without_rust`).
- Engine changes are always verified either via a valid receipt (`linux-checked`,
  `platforms`, `glibc-floor`) or via `fast` with clippy, wasm, and recursion checks
  (`engine_always_verified`).
- The job schedule in `ci.yml` agrees with `result.ts` (`requiredJobs`) in every
  reachable configuration (`result_agrees_with_ci_yml`).

### Finding caught while modeling `gha_ci.tal`

Cross-checking the `staticPath()` allowlist in `scripts/ci/plan.ts` against every
tracked file mapped only to `ci_scripts` in `tests/test-units.conf` exposed a
52-file gap: static CI/release files such as `CHANGELOG.md`, `Dockerfile`,
`.github/actionlint.yaml`, `.github/allowed_signers`, `.github/actions/*/action.yml`,
`scripts/{package.json,bun.lock,biome.json,tsconfig.json}`, `scripts/{conformance,z3}/*.ts`,
`scripts/third_party/licenses/*`, bundled library license files, and `tests/self/*_map.json`
fell out of `staticPath()` and triggered the full `fast` job instead of the free
static lane. Expanding `staticCiFiles` and the path patterns in `scripts/ci/plan.ts`
closed the gap.

## `release_deploy.tal`

Models the v0.7.0 public launch state machine across `.github/workflows/release.yml`,
`site-deploy.yml`, and `container.yml`: repository visibility flip, workflow
enablement, publishing the pinned draft release, manual `workflow_dispatch` on
protected `main` (`MODE=pin`, `tag=v0.7.0`), and flipping the GHCR package to public.

Properties checked:

- GHCR images can never become public while the repository is private or the release
  is unpublished (`ghcr_public_requires_public_published_release`), and `container.yml`
  skips publication while the repository is private (`container_skips_private_repo`).
- `talia.run` never deploys verified v0.7.0 assets before the release is published
  (`site_verified_requires_published_release`).
- Reachability checks confirm both the clean zero-red-run launch path
  (`option_a_clean_launch`) and the failure modes of enabling `site-deploy.yml`
  before publish (`premature_site_enable_hits_bunx`) or publishing while private
  (`premature_private_publish_skips_container`).

## `release_provenance.tal`

Models subsystem-scoped release provenance (`talia-provenance-v3`) across
`scripts/release/provenance.ts`, `scripts/release/qualify.ts`,
`.github/workflows/gate.yml`, `.github/workflows/gate-platform.yml`, and
`.github/workflows/release.yml` (15,118 states, 94,268 transitions).

Properties checked:

- No release publishes without a verified receipt bound to the exact current tree
  (`release_requires_current_verified_receipt`).
- Any core engine edit requires a full 3-platform qualification at the current tree
  (`core_change_requires_full_rq`).
- Every changed leaf subsystem (`workbench`, `cli`, `tla_import`) must be covered by
  all 3 platforms at the exact current tree
  (`every_changed_subsystem_verified_on_all_platforms`).
- A scoped delta receipt requires a qualified full-RQ base, clean core-to-leaf module
  boundaries, and zero core edits (`scoped_receipt_requires_clean_isolation`).
- Carry-forward receipts never cover code or subsystem edits
  (`carry_forward_never_covers_code`).
- Reachability checks confirm clean carry-forward (`clean_carry_forward_release`),
  multi-subsystem scoped delta without full RQ (`clean_scoped_multi_subsystem_release`),
  and full RQ after a core edit (`clean_full_rq_release`).
