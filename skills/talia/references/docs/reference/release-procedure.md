# Release procedure

Qualify each target on a clean host before publishing a release. You can repeat qualification
locally as often as necessary. The maintainer must approve tagging and publication.

Repository scripts never tag, push, publish, sign or delete releases. The maintainer can use
`bun scripts/release/provenance.ts sign` to sign the provenance receipt alone.

[Choosing a workflow](https://talia.run/docs/development/testing-and-releases#choosing-a-workflow)
explains which tests run before tagging. You can run **Release qualification**
(`gate.yml`) manually to check a platform. Release verifies the signed
[receipt](#provenance-receipt) even if those tests passed.

<!-- figure:ReleaseFlowFigure -->

## Approval gates

Before declaring a release candidate, the maintainer must approve:

- the version and frozen compatibility surfaces;
- every target and minimum platform baseline in [installation](install.md);
- signing, notarization, publisher accounts, and key custody;
- every open decision that blocks the release, and every accepted exception.

Do not present host-only evidence as a cross-platform release qualification.

## Host qualification and packaging

On a clean checkout for each native target, run `git submodule update --init vendor/z3`
from the repository root to fetch the pinned Z3 source. Use Rust 1.99.1, cargo-nextest
0.9.150, Lean from `proofs/lean-toolchain`, Python 3, Bun 1.4.3 and Just.
Install CMake 3.26 or newer, a C++20 compiler and Make or Ninja for Z3.

Match `.github/actions/setup-jvm/action.yml` for Java 21 and the checker downloads.
Set `TALIA_JAVA` and `TALIA_LEAN` to the executables, `TALIA_APALACHE` to the
Apalache 0.62.3 launcher and `TALIA_TLC_JAR` to the TLC 1.7.4 jar. Set
`TALIA_TLC_PINNED` to the TLC 1.8.0 jar and CommunityModules jar, separated
by a colon. Verify the downloads against the hashes in the action.

**Why Zig on Linux?** A binary built on a newer Linux machine can require a newer glibc
than our users have. We use [Zig as Rust’s linker](https://actually.fyi/posts/zig-makes-rust-cross-compilation-just-work/)
to [target glibc 2.31](https://github.com/rust-cross/cargo-zigbuild#specify-glibc-version)
on x64 and ARM64. Install the versions of Zig and cargo-zigbuild pinned in `release.yml`.
The macOS build uses plain Cargo. People installing a release need neither build tool.

Fetch dependencies before running offline checks.

```sh
cargo fetch --locked
cargo fetch --locked --manifest-path experiments/emitter/Cargo.toml
cargo fetch --locked --manifest-path tools/talia-fuzz/Cargo.toml
(cd scripts && bun install --frozen-lockfile --ignore-scripts)
```

For a standalone rehearsal, use a fresh directory on each host. The
[release qualification steps](#making-a-receipt) run the same conformance
stages separately from packaging, so you can skip this rehearsal on a qualified tree.

```sh
TALIA_REF_BIN=$(bash scripts/lean/build_talia_ref.sh) || exit 1
export TALIA_REF_BIN
bun scripts/release/release_dry_run.ts --out artifacts/release-dry-run-linux-x86_64
```

The dry run starts with the full `check_conformance.py --profile release` suite and stops at the
first failure. It builds the executable and its linked Z3 from source in an empty Cargo target
directory, offline from the lockfile. It checks Linux binaries
against the glibc 2.31 minimum and verifies `SHA256SUMS` before safely unpacking the archive.

The standalone compiler checks run again on the executable from the archive.
With an empty tool cache, the dry run exercises that executable through `--version`,
`doctor`, compilation and both native and symbolic checks. It saves `dry-run.json`, conformance
logs and release metadata. A run with `--skip-conformance` is incomplete on its own.

Review the following evidence for each target.

1. For a standalone rehearsal, `conformance/profile.json` reports a pass, no skipped
   stages and unchanged inputs. Expect `qualification_complete` to be true in `dry-run.json`.
   During publication, all three targets use the signed [receipt](#provenance-receipt)
   and record `release_profile` as `skipped` and `qualification_complete` as false.
2. In both cases, check that `dry-run.json` and `packaged-binary/binary.json` report a pass
   and that `binary_sha256` matches the manifest member with role `talia`.
3. The archive target, binary suffix, members, tool versions, and hashes match
   the release manifest.
4. `SHA256SUMS` verifies on a second clean machine of that platform.
5. The changelog, the [installation](install.md) page, the
   [compatibility policy](compatibility.md), the copyright holder named in
   `LICENSE-MIT`, and the signing state match the approvals for this release.

Preserve all dry-run logs, manifests, checksums, signatures, and the exact source
revision.

## Repository settings

Configure these options manually in the GitHub repository settings. Workflows leave them unchanged.

- In GitHub's Actions settings, open General and select "Require approval for all external
  contributors" for fork pull requests. Checks then wait for a maintainer's approval.
- Set required reviewers for the `release` environment before step 4 of [Publish](#publish).
- Check that the organization allows publishing a public container package. If
  `ghcr.io/clairbridge/talia` already exists, confirm that `CLAIRBRIDGE/talia` has
  write access under the package's **Manage Actions access** settings.
- Before the first release, configure `site-deploy.yml` in the following order.

  1. Create the Cloudflare Pages project for `talia.run` with `main` as its production branch and
     `talia.run` as its custom domain. The workflow uploads the finished site to that branch, so
     Cloudflare skips the build. For a Direct Upload project, set the production branch at creation
     time or through the API.

     ```sh
     wrangler pages project create NAME --production-branch main   # NAME: the Pages project
     ```

     Only Git-connected projects expose that setting in the dashboard. Disable automatic deployments for Git-connected projects.
  2. Create a Cloudflare token with only the Account / Cloudflare Pages / Edit permission for this
     account. Exclude all other accounts, zones and permissions, including DNS, Workers, R2, KV, D1,
     account settings and API tokens.
  3. Create the GitHub `site` environment manually before the first workflow run. Otherwise GitHub
     creates an unrestricted environment on first use, so a job on any branch can name that
     environment and obtain the token.
     - Under "Deployment branches and tags", choose "Selected branches and tags" and allow the
       tag pattern `v*` plus protected branch `main` (so documentation updates can deploy from `main`
       while pinning a published release's verified binaries). Require the same reviewers as `release`.
       Add `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID` as secrets and set
       `CLOUDFLARE_PAGES_PROJECT` to the Pages project name.
  4. Keep `CLOUDFLARE_API_TOKEN` in the environment only. An organization secret or a repository
     secret in any repository using these workflows would expose the token to jobs outside the
     environment.

  On the first deployment run, verify each of the following in the workflow logs and live site:

  - that the token's one permission is enough for `wrangler pages deploy` to an existing project;
  - that the deploy becomes production and not a preview;
  - the content type that is served for `/install`;
  - that `bunx --no-install` finds the locked wrangler on the runner;
  - that the workflow selects the newest published stable version and downloads the site archive
    and `SHA256SUMS` from that release;
  - that a manual docs deploy from protected `main` pins the chosen published release's verified
    `/install` script and `talia.wasm` binary without shipping unreleased binaries.

  Wrangler's version is pinned in `site/bun.lock`.
- Branch protection on `main`.
  - Setting: pull requests only, with the CI checks required and an approving review.
  - Why: without it, an account that can push to `main` directly can add its own key in one push and then a receipt
    signed with that key in a second push, which skips the full checks. (The first push adds the key, and the full
    checks run. The second adds a receipt, and the light path runs, because the key list now comes from the commit
    before it.)
- Review of the files that decide what runs and what is trusted.
  - Setting: every change under `.github/` (the workflows and `.github/allowed_signers`) and every change of
    `scripts/release/provenance.ts` needs the maintainer's review.
  - Why: **on a pull request the hosted service runs the pull request's own copy of the workflows, so a pull request
    that changes `.github/` decides what its checks run, so only this review stops it.** Reading the verifier from the
    base protects only against a pull request that leaves `.github/` alone.
  - The repository has no `CODEOWNERS` file. Without it, "an approving review" in branch protection accepts any
    reviewer with write access, so the maintainer's review is enforced by a setting only while the maintainer is the
    only account with write access. The maintainer may add the file later.
- A tag protection rule (a ruleset) for `v*`, so that only the maintainer can push a release tag.

Configure these settings yourself before the first run.

### Build runners

Leave `TALIA_CI_RUNNER`, `TALIA_GATE_RUNNER` and `TALIA_RELEASE_RUNNER` unset to use GitHub
runners. Each workflow reads its own repository variable when the provider is `auto`.
Set it to `github` or `blacksmith` to select a provider.

With `TALIA_CI_RUNNER=blacksmith`, builds and tests use Blacksmith for both fork and
same-repository pull requests. Classification, receipt verification, page checks and
the final CI result use GitHub runners. PRs never use the private VM or R2 credentials.

For public repositories, require approval for all external contributors in
[Actions settings](#repository-settings). GitHub waits for approval before starting
any job, including classification. Review workflow changes before approving a run.
The PR can change which jobs run and which runners they request.

The `vm` option is for Linux x64 work in a private repository. Set `TALIA_VM_REPO` to
`owner/repository`. CI and Release qualification accept the protected default branch
or protected `main`.
For a release, set `TALIA_VM_RELEASE_REF` to the exact protected tag ref, for example
`refs/tags/v0.7.0`, before pushing the tag. Other refs fall back to GitHub.
The release's ARM64 jobs use GitHub when the provider is `vm`.

### Optional Z3 cache

CI and release qualification download reviewed archives directly from
`https://z3.talia.run/<sha256>.zip`. Runs inside forks compile Z3 from source.
Release packaging always compiles the pinned Z3 source. Only the archive
publisher needs access to the private bucket.

1. Create the private R2 bucket `talia-z3-cache`. Set the repository variables
   `Z3_R2_ACCOUNT_ID` and `TALIA_Z3_TRUSTED_REF`. Use one account ID for all runners
   and a protected branch ref such as `refs/heads/main`. Leave the account ID unset
   at the environment level so no environment overrides it.
2. Restrict `z3-publish` to that branch. Set `Z3_R2_ACCESS_KEY_ID` and
   `Z3_R2_SECRET_ACCESS_KEY` in that environment.
3. For optional Blacksmith publication, first restrict `z3-publish-blacksmith` to the
   same branch and configure its required reviewers. Give it separate secrets named
   `Z3_BLACKSMITH_R2_ACCESS_KEY_ID` and `Z3_BLACKSMITH_R2_SECRET_ACCESS_KEY`. Then set
   the repository variable `TALIA_Z3_BLACKSMITH_ENABLED` to `true`.

Limit every key to `talia-z3-cache`. Both publishers need `GetObject` and
`PutObject` to upload and verify
archives. For an identity without a reviewed pin, the publisher also calls
`ListObjectsV2` (`s3:ListBucket`) to check for an archive awaiting review. If listing
fails, publishing stops before compilation. Check the publisher's bucket permissions.

Run `z3-publish.yml` manually on the trusted branch. Choose the consumer runner and
profile. GitHub is the default provider. A matching verified installation skips
publication. If an unreviewed archive exists, review it before requesting another
build. Select `rebuild` only for a deliberate source rebuild. New archives use a
conditional upload and read-back check.

Before updating `scripts/z3/z3-pins.json`, download the private archive and check its
SHA-256 digest against the publisher’s output. Inspect the license, headers, build key,
static library and checksum. Check the compiled strings for private build paths.
Rebuild with relative paths if needed.

Copy each reviewed library ZIP to the separate public bucket behind `z3.talia.run`. Use the
full lowercase SHA-256 digest as the filename followed by `.zip`. Never overwrite an
existing object. Download the public copy without credentials, verify its digest and
link a test program on the target platform before merging the pin. Keep the private
bucket and its credentials separate from the public downloads.

#### Updating the Z3 source pack

CI and release qualification share a Git pack across all platforms. When
`vendor/z3` changes, make a new pack from a clean upstream checkout. Run these
commands from the Talia root.

```sh
pin=$(git rev-parse HEAD:vendor/z3)
git -C vendor/z3 rev-list --objects --no-object-names --max-count=1 "$pin" > objects.txt
git -C vendor/z3 pack-objects --stdout < objects.txt > source.pack
sha256sum source.pack
```

Verify that the pack contains only that commit and its tree, including
`LICENSE.txt`. Upload it as `<sha256>.pack` to the same public bucket. Record
the commit and digest in [source.ts](../../scripts/z3/source.ts). Test all
three platforms on staging with the Git remote disabled. Without a matching
pack, CI shallow-fetches the submodule. Release packaging and the library
publisher always fetch upstream.

#### Library fallback

CI falls back to a source build if the pin is missing, the download fails or the
library is incompatible.

When Release qualification runs on Blacksmith in a private repository outside forks,
the protected branch must match `TALIA_Z3_TRUSTED_REF` for the following reuse. If the release job
builds Z3 from source, it sends the library and headers to the hooks job in a private
artifact. GitHub retains the artifact for one day. A cache hit skips this upload.

The hooks job checks the artifact ID, digest, repository, commit, branch, run attempt,
platform and runner label. CMake checks the full build key and the library checksum.
The job skips R2 and both persistent Cargo caches. A missing artifact, changed digest
or incompatible key stops the job. Rerun Release qualification to create a new matching pair.

## Provenance receipt

A provenance receipt (`.github/provenance.json`) records which [tier](#the-tiers) of checks
passed on a particular source tree. The maintainer signs it locally with an SSH key using
`ssh-keygen -Y sign` and the `talia-provenance` namespace. Hosted workflows verify the signature
against `.github/allowed_signers` before skipping any covered tests.

### Which key list a check trusts

Each workflow gets its verifier and trusted signing keys from a revision selected independently
of the receipt.

| Run | Where the verifier and `.github/allowed_signers` come from |
| --- | --- |
| `ci.yml` on a pull request from the repository | The base commit. |
| `ci.yml` on a push to `main` | The commit before the push. A push with no such commit takes the checks of a pull request with no receipt. |
| A hand run of `ci.yml`, and a pull request from a fork | No receipt is ever used. |
| `release.yml` | The tip of the default branch, fetched at run time, not the tag. |

The release tag usually points to the tip of the default branch. In that case the trusted key
list also appears in the tagged commit. The [repository settings](#repository-settings) protect
that list by requiring a reviewed merge to change `main`.

### The tiers

A test compares this table with the authoritative command lists in `scripts/release/provenance.ts`.
`BASE` denotes the base commit and `OUT` an output directory.

| Tier | Commands that passed | Used by |
|---|---|---|
| `join` | `just check`, `just test-join BASE`, `just wasm-check`, `just check-release-hooks` | `ci.yml`: a `land/*` pull request, a push to `main` |
| `release` | `just test-default`, `just test-hooks-only`, `just test-storage`, `python3 -B scripts/conformance/check_conformance.py --profile release-supplement --out OUT`, `just test-unit lean_talia`, `python3 -B tests/symbolic-seeds/run.py --cargo-profile release-hooks --features test-hooks`, `just fuzz-replay` | Linux x64 evidence for `release.yml` |

The release receipt also requires a report for each ARM64 platform.

### Making a receipt

#### Join

Run the join commands on a clean checkout of the commit you intend to sign.

```sh
just provenance-sign join --base BASE   # sign the join receipt; BASE is the commit test-join compared with
git add .github/provenance.json && git commit -S -m "Provenance receipt: join"   # commit it as the last commit
```

For a join receipt, use the same `BASE` you passed to `just test-join BASE`.
The signing command requires a strict ancestor of the commit you sign. CI also checks that
`BASE` matches the pull request's base commit or the commit before the push.

#### Freeze the release

Finalize the version in the manifests, installer, citation and changelogs.
Update Talia's entry in `Cargo.lock`, `experiments/emitter/Cargo.lock` and
`tools/talia-fuzz/Cargo.lock`. In `site/`, set `TALIA_BIN` to the new CLI and
run `bun run talia:record`. Review the version in `engine.json` and the project
minimum in `commands-data.json`. Commit the records before collecting evidence.
Use the publication date recorded by GitHub Releases. Freeze the resulting source tree.
Any change to those files requires fresh qualification. The Linux x64
run and the two ARM64 runs can start together. Each platform runs the full
release Nextest suite once, with Lean. The `release-supplement` profile
runs all other stages of `release`, including the emitter tests. Keep the
supplement with the Nextest results for that platform.

#### Linux x64

Use a clean checkout and the [host tools](#host-qualification-and-packaging).
For the storage tests, set `RUNNERS` to the shared runner directory containing
`current/test.py`, `BUILD` to its scratch build directory and `OUT` to a new
storage results directory. Use a separate fresh directory for qualification
reports, outside the checkout or under the ignored `artifacts/` directory.

```sh
just doctor
TALIA_REF_BIN=$(bash scripts/lean/build_talia_ref.sh) || exit 1
export TALIA_REF_BIN
just qualify-release artifacts/linux-x64
```

Review all seven results. Keep `linux-x64.json` beside `profile.json`. The
signing command checks the supplement and compares its SHA-256 digest with
the one in the local report.

#### Linux and macOS ARM64

In `CLAIRBRIDGE/talia`, start **Release qualification**
on the protected branch with `qualify=true` and `platforms=non-local`.
Leave `filter` and `focus` empty. To repeat only one platform, choose
`linux-arm64` or `macos-arm64` on the same frozen tree.
Diagnostics with `qualify=false` cannot supply release evidence.

Download `linux-arm64.json` and `macos-arm64.json` from the corresponding
qualification artifacts into `artifacts/`. Check each report’s commit against
the revision that ran the tests. Open the linked workflow attempt and
check that all release shards, hook tests and supplemental checks passed.
Compare the test counts and artifact IDs with the job summaries and logs.
The signature attests to your review. Offline verification checks the signed
reports but cannot verify the workflow history.

#### Check the source tree

From the clean checkout used for signing, print the commit ID and tree ID.

```sh
bun --no-env-file -e 'import { source } from "./scripts/release/provenance.ts"; console.log(source(process.cwd()))'
```

Compare `tree` with all three reports. The calculation excludes only
`.github/provenance.json`. If a tree differs, qualify the intended source
before signing. Both ARM64 reports must link to runs in `CLAIRBRIDGE/talia`.

#### Sign and verify

Sign from the verified checkout. Review the receipt before committing.
It includes the original commit IDs, workflow URLs, artifact IDs and test
counts. Committing it to a public repository makes those details public.

```sh
just provenance-sign release \
  --linux-x64 artifacts/linux-x64/linux-x64.json \
  --linux-arm64 artifacts/linux-arm64.json \
  --macos-arm64 artifacts/macos-arm64.json
git add .github/provenance.json
git commit -S -m "chore(provenance): release receipt"
just provenance-verify release --require-platforms
```

For a join receipt, verify with `just provenance-verify join`.

The signature covers the entire tree except the receipt file. Commit the receipt last before
tagging or pushing. Even a one-line documentation edit changes the signed contents, so
verification fails. CI runs its checks without the receipt and Release stops. A merge that
preserves the tree keeps a release receipt valid.

## Release candidates

For a release candidate such as `v0.8.0-rc.1`, use `0.8.0-rc.1` throughout the
[version update](#freeze-the-release). Follow [Publish](#publish) through draft review.
Release builds the same native and site archives and marks the draft as a prerelease.
If you publish it for testing, keep that box checked. Only stable releases publish
images or deploy to production Pages. Manual deployment also excludes candidates.

A stable release needs its own version, qualification, receipt, signed tag and draft.
Leave the candidate tag and assets intact.

## Publish

A human maintainer must carry out every publication step, including opening the pull request,
pushing, tagging and publishing. An agent may help with preparation only.

1. Run the release benchmark. Public speed numbers come only from this run, on one
   Linux machine.
2. Update the version and the changelog in a pull request, and merge it to `main`.
   CI runs on `main` (and `release.yml` verifies that the tag matches `Cargo.toml`,
   `scripts/install.sh`, and a finalized `CHANGELOG.md` heading before packaging).
3. [Qualify the frozen tree and sign the release receipt](#making-a-receipt).
   Land the receipt alone through the protected branch. Run
   `just provenance-verify release --require-platforms` on the exact commit to tag,
   then create and push the signed annotated tag `v<version>`.
   - Every run of `release.yml` requires a `v*` tag and a three-platform release
     receipt that verifies against the signers at the tip of the default branch.
   - Release builds, unpacks and checks each package. It reuses the signed suite results.
   - To retry packaging, rerun all jobs so the draft uses artifacts from one attempt.
4. Approve the `release` environment.
   - The workflow makes a draft GitHub release with the native archives, their manifests,
     `talia-site-<version>.tar.gz` and one `SHA256SUMS` covering all these files.
   - Set required reviewers on the `release` environment in the repository settings before pushing
     the tag.
5. Do the review above using the draft and the workflow artifacts. For `v0.7.0`, check that
   the draft title reads `Talia 0.7`. The software is in beta. The tag has no prerelease suffix,
   so the workflow leaves the GitHub prerelease box unchecked.
   Verify `SHA256SUMS` on a second clean machine of each platform.
6. Review the `wasm` job and the site archive in the draft.

   - `just wasm-check` builds `talia.wasm`, checks that it holds no test hook, runs
     `scripts/build/wasm_smoke.mjs` on it, and compares its check JSON with the native CLI
     built in that job.
   - `just site-check` uses the release `talia` that `just wasm-check` built. The site check builds
     `site/` with the native binary and `talia.wasm` from the tagged commit. It compares recorded
     model views, diagrams, checks, state grids and demo data with the outputs of both builds and
     checks internal links. It excludes examples typed directly into the documentation.
   - The archive contains the checked `out/` directory, including `talia.wasm`, and a
     `site-source` file. Its two lines must match the tag and the full commit ID, in that order.
7. After final review, publish the approved draft in the GitHub UI. For a
   [release candidate](#release-candidates), stop here. For a stable release, monitor
   [container publication](#verify-the-container-image) alongside the site deployment.
8. Approve the `site` environment and monitor `site-deploy.yml` when you publish the release.
   It downloads the site archive and `SHA256SUMS` from the published release, verifies the
   checksum, tag, commit and installer, then deploys `out/` to Cloudflare Pages. The release
   keeps the archive after the temporary Actions artifacts expire.
   - The site build copies `scripts/install.sh` of that commit to `site/out/install`, and
     `just site-check` fails when the two differ, so the site serves the install script at
     `https://talia.run/install`.
   - Automatic deployment selects the highest published stable version, regardless of publication date.
     For example, `v0.7.10` follows `v0.7.2`, and `v0.8.0` follows both. After
     deployment the workflow compares the unique build ID in `/index.txt` with the build and checks
     `/install` against the tagged script. Repeat the `/install` comparison manually on the tag.

     ```sh
     # The served install script must be the script of the tag.
     curl -fsSL https://talia.run/install -o served-install.sh && cmp served-install.sh scripts/install.sh
     ```

   - If a served file differs, see [A deploy that went wrong](#a-deploy-that-went-wrong).
   - A manual deployment can restore a published stable release even if a newer one exists. Set "Use workflow
     from" and the workflow input to the same tag. The `site` environment accepts only `v*` tags,
     and the workflow checks out `refs/tags/<tag>`. Choose a published release that includes the
     checked site archive and its checksum. There is no need to rebuild the site or rerun Release.
9. Skip `cargo publish` for the beta. Talia is absent from crates.io, and `publish = false` in
   `Cargo.toml` blocks publication. Run `cargo publish` only when crate publication is enabled. A
   published crate cannot be deleted, only yanked.
10. Announce the release.

Archive signing begins with `1.0.0`. Beta archives are unsigned.

### Verify the container image

Publishing a stable release starts `container.yml`. Creating a draft or pushing a tag
does not. The workflow checks both Linux archives against the release checksums and
manifests, then tests each image on its native architecture before publishing a single
version tag. For `v0.7.0`, the tag is `ghcr.io/clairbridge/talia:0.7.0`.

GitHub [creates private packages by default](https://docs.github.com/en/packages/working-with-a-github-packages-registry/working-with-the-container-registry).
Before making the package public, review every version and confirm the repository link.
[Public visibility is permanent](https://docs.github.com/en/packages/learn-github-packages/configuring-a-packages-access-control-and-visibility#configuring-visibility-of-packages-for-an-organization).

Before announcing the image, check the index digest and both `linux/amd64` and
`linux/arm64` entries. On each architecture, use a host signed out of GHCR and run
the [Docker checks](install.md#docker) with a small model.

```sh
image=ghcr.io/clairbridge/talia:0.7.0
docker buildx imagetools inspect "$image"
docker pull "$image"
docker run --rm "$image" --version
```

Match the index digest to the workflow summary and save it with the release evidence.
If a job fails before publication, rerun all jobs in `container.yml`. Both images must
come from the same attempt. If the tag already exists, hold the announcement and
inspect the published image. Never replace a published tag.

## Rollback

If qualification fails before publication, keep the failed run's evidence. Fix the problem and
generate a fresh archive in a new directory. Never overwrite earlier evidence or reuse a
checksum file.

If bad artifacts are uploaded but not announced, disable or remove those
artifacts using the hosting service's audited controls, record exactly what was
withdrawn, and rerun qualification. Do not move or silently replace a published
tag.

After a release is public, publish a clear advisory. If the bytes are unsafe or
incorrect, mark the release withdrawn through the hosting service and direct
users to the last good version. Repair through the patch-release flow below.
Never upload different bytes under the same filename/version or rewrite the
existing tag. Rotate credentials and signatures separately if compromise is
suspected.

### Restore a previous version

Use the installer from the last verified checkout. Set `good_version` to its version
without the `v` prefix and `index_digest` to its recorded `sha256:…` image index digest.
Verify an existing installation before relinking it. The installer checks the archive
on download only.

```sh
TALIA_VERSION="${good_version:?}" sh scripts/install.sh
image="ghcr.io/clairbridge/talia@${index_digest:?}"
docker pull "$image"
docker run --rm --pull=never "$image" --version
```

Before the first release, record who can restore the previous Pages deployment and
how to identify it. If no known good tag or image exists, stop distribution and
withdraw the affected files. Restore the saved site if available, or disable the
download links until a verified patch is ready.

### A deploy that went wrong

After step 8, the deployment workflow compares the live copies of `/index.txt` and `/install`
with the build. The result determines which action to take.

- If `/index.txt` differs, `talia.run` is serving a different build. Check the Pages project's
  production branch to see whether the deployment went to a preview.
- If only `/install` differs, the new site is already live. To roll back, run the deployment
  workflow manually from the previous verified stable tag and supply that same tag as input.

## Patch release

Branch from the affected published revision, apply only the necessary fix and
targeted regression tests, and bump the patch version. Add a changelog entry
that states the affected versions, user-visible impact, migration or mitigation,
and whether artifact/protocol semantics changed.

Rerun the full native target matrix for the patch. Passing results for an earlier release apply only
to that build. Generate new archives, release manifests, checksums,
and signatures. Verify installation and the repaired scenario on clean target
hosts. Publication is still a separate step that the maintainer authorizes. Preserve links
between the incident/advisory, failing evidence, fix revision, and replacement
artifacts.
