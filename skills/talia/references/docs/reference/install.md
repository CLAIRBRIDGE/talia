# Installation

The `talia` binary includes the native Rust checker and the Z3 symbolic solver. You can run your
first check without installing Java or TLC. The same binary provides the language and MCP
servers, viewer, local workbench, formatter and TLA+ compiler.

Use the installer on Apple Silicon Macs running macOS 13.3 or newer, or on x86-64 and ARM64 Linux
systems with glibc 2.31 or newer. On Intel Macs, build from source. On Windows, see
[Docker](#docker) for the Linux container option.

## Quick install

Talia is in beta. The language and command line may change before 1.0.

The installer downloads a published archive for your platform. To try a version before
publication, [build from source](#build-from-source).

```sh
curl -fsSL https://talia.run/install | sh
```

The script unpacks Talia into `$HOME/.local/opt/talia/talia-<version>-<target>`
and links `$HOME/.local/bin/talia` to it. If `$HOME/.local/bin` is missing from `PATH`, the
installer prints the directory to add to your shell startup file without editing the file itself.

Verify the install:

```sh
talia --version
talia doctor
```

Use `talia doctor` to see which optional tools Talia found. An `unavailable` entry means you can
skip that tool unless you need a feature that uses it.

To inspect the script before running it:

```sh
curl -fsSL -o talia-install.sh https://talia.run/install
less talia-install.sh
sh talia-install.sh
rm talia-install.sh
```

## Docker

After the 0.7.0 image is published, you can run Talia in a Linux container on x86-64 or ARM64.
On Windows, configure Docker to run Linux containers.

From the directory containing `model.tal` and its imports, run these commands in a POSIX shell.
The first check explores reachable states. The second uses the linked Z3 solver to check
safety properties through step 10.

```sh
image=ghcr.io/clairbridge/talia:0.7.0
docker run --rm -v "$PWD:/work:ro" "$image" check model.tal
docker run --rm -v "$PWD:/work:ro" "$image" check model.tal --engine symbolic --length 10
```

In PowerShell, run the native check from the same directory.

```powershell
docker run --rm --mount "type=bind,source=$($PWD.Path),target=/work,readonly" ghcr.io/clairbridge/talia:0.7.0 check model.tal
```

The image runs `talia` as a non-root user. It needs permission to read the files in the
mounted directory. The mount is read-only. The image omits Java, TLC, Apalache and Lean.

## Supported platforms

| Target | Minimum |
| --- | --- |
| `aarch64-apple-darwin` | macOS 13.3 on Apple Silicon |
| `x86_64-unknown-linux-gnu` | glibc 2.31 on x86-64 |
| `aarch64-unknown-linux-gnu` | glibc 2.31 on ARM64 |

On Linux the installer checks glibc with `getconf GNU_LIBC_VERSION` before downloading. On
macOS, check the OS version yourself.

The beta has no prebuilt archive for Intel Macs (`x86_64-apple-darwin`), so the installer exits
with `unsupported platform`. You can build from source, but the beta does not include Intel Macs
in release qualification. There is no native Windows release. WSL remains untested.

Under the [compatibility policy](compatibility.md), raising a minimum or
dropping a target is a major change, while adding a target is minor.

## Installer options and verification

The installer requires `curl`, `tar` and either `sha256sum` or `shasum`.
It defaults to `0.7.0` and downloads the archive and `SHA256SUMS` for tag `v0.7.0` from
[GitHub Releases](https://github.com/CLAIRBRIDGE/talia/releases).
It verifies the SHA-256 hash before unpacking the archive.

Each version has its own directory under `$HOME/.local/opt/talia`.
The symlink at `$HOME/.local/bin/talia` selects the active binary.

### Rerunning the installer

The installer runs without `sudo` and leaves your shell startup files alone. The only file it
can replace is the `talia` symlink. Before updating that link, it checks the requested version.

- For a new version, the installer downloads and checks the archive, extracts it into a
  version-specific directory and updates the symlink. It reports the previous target and refuses to
  replace a regular file or a symlink to a directory.
- If the version is already installed, the installer reuses the existing binary without downloading
  or verifying it again. It updates the symlink only if you own both the version directory and its
  `talia` binary and neither is writable by the group or others. Otherwise it exits with an error.
- If the version directory exists but lacks a `talia` executable, the installer exits without
  changing the directory. It also leaves any regular file at the intended symlink path untouched.
  See [Troubleshooting](#troubleshooting).

| Variable (default) | Meaning |
| --- | --- |
| `TALIA_VERSION` (`0.7.0`) | Published version to install, without the `v` prefix. |
| `TALIA_INSTALL_ROOT` (`$HOME/.local/opt/talia`) | Absolute path to the parent install directory, writable only by you. |
| `TALIA_BIN_DIR` (`$HOME/.local/bin`) | Absolute path to the directory where the `talia` symlink is created. |
| `TALIA_RELEASE_BASE_URL` (GitHub releases URL below) | HTTPS or `file://` mirror containing `v<version>/` directories. |

The default mirror is `https://github.com/CLAIRBRIDGE/talia/releases/download`. To choose a
version and put the symlink in a different directory, set the variables on the `sh` command.

```sh
# Install 0.7.0 and create the talia link in $HOME/bin (both paths absolute).
curl -fsSL https://talia.run/install | TALIA_VERSION=0.7.0 TALIA_BIN_DIR="$HOME/bin" sh
```

To install manually, download `talia-<version>-<target>.tar.gz` and `SHA256SUMS`
from the release, verify the archive's SHA-256 against `SHA256SUMS` with
`sha256sum` or `shasum -a 256`, and unpack it with `tar -xzf`.

Beta archives are unsigned under the [compatibility policy](compatibility.md).
Compare the SHA-256 hash with the published release metadata before unpacking.

| Contents | Files |
| --- | --- |
| Program and instructions | `talia`, `README.txt` |
| Licenses and notices | `LICENSE-APACHE`, `LICENSE-MIT`, `THIRD-PARTY-NOTICES.txt` |
| Release details | `TOOLCHAIN.json`, `CHANGELOG.md`, `docs/reference/known-limits.md` |

## Build from source

Install Rust (edition 2024), CMake 3.26 or newer, a C++20 compiler, Python 3,
and Make or Ninja, then build from a checkout:

```sh
git clone https://github.com/CLAIRBRIDGE/talia.git
cd talia
git submodule update --init vendor/z3
cargo install --path . --locked
```

After cloning, run the submodule and Cargo commands from the repository root. Cargo builds the pinned Z3 5.1.0
submodule from `vendor/z3` and links it into `talia`, so symbolic checks need
no separate solver. Check the build with `talia --version` and `talia doctor`,
which prints the linked Z3 version.

## Optional tools

The built-in tools cover native and symbolic checks and the usual editing workflow. Your choice
of engine (`--engine`) or certification flag determines which additional tools you need.

| Tool | Version | Needed for | Where Talia finds it |
| --- | --- | --- | --- |
| Java | 11 or newer | `--engine tlc`, `parity`, `apalache` | `TALIA_JAVA`, or `PATH` (Homebrew OpenJDK first on Apple Silicon) |
| TLC | 1.7.4 | `--engine tlc`, `parity` | `TALIA_TLC_JAR`, or the cache managed by `talia setup` |
| Apalache | 0.62.3 | `--engine apalache`, `parity-symbolic` | `TALIA_APALACHE`, or `PATH` |
| Lean | 4.24.0 | `compile --certify-translation`, `check --certify-translation` | `TALIA_LEAN`, or `PATH` |
| `talia-ref` | output format `talia-ref-trace 2` (Lean 4.24.0) | `check --certify` | `TALIA_REF_BIN`, or beside `talia` |

Beta archives do not include `talia-ref`. Build it from the repository root and point `TALIA_REF_BIN` at the built executable:

```sh
export TALIA_REF_BIN="$(bash scripts/lean/build_talia_ref.sh)"
```

For TLC checks, install Java 11 or newer and run `talia setup`. It downloads
the pinned TLC 1.7.4 jar, verifies its SHA-256, and stores it in
`$XDG_CACHE_HOME/talia` (or `~/.cache/talia`). On an offline machine, install a
trusted local copy instead:

```sh
talia setup --jar /path/to/tla2tools-1.7.4.jar
```

## Upgrading

If you installed Talia with the installer script, run `talia upgrade` to check and install a newer
published release in place:

```sh
talia upgrade --check           # check for a newer release without modifying disk
talia upgrade                   # download, verify SHA-256, and switch the symlink
talia upgrade --version 0.7.1   # install or switch to a specific version
talia upgrade --json            # emit a structured JSON result
```

`talia upgrade` uses the same layout (`$HOME/.local/opt/talia` and `$HOME/.local/bin/talia`),
glibc check, SHA-256 verification, and symlink safety rules as the installer. If your `talia`
binary is managed outside `$HOME/.local/opt/talia` (for example by Cargo, Homebrew, or a container
image), `talia upgrade` exits with an explanation instead of overwriting it.

You can also upgrade or switch versions by rerunning the installer script directly with
`TALIA_VERSION=<version>`. See [CLI reference: Upgrade](cli.md#upgrade) for all flags and
environment overrides.

## Update and remove

To update or switch versions, rerun the installer with `TALIA_VERSION=x`. Omit `TALIA_VERSION`
to install the current default release. The installer can
[reuse a version you already have](#rerunning-the-installer) by changing the target of
`$HOME/.local/bin/talia`. Delete older version directories under `$HOME/.local/opt/talia`
when you no longer need them.

For a source build, update the checkout with `git pull`, then run
`git submodule update --init vendor/z3` and `cargo install --path . --locked`.

To uninstall, remove the symlink `$HOME/.local/bin/talia` and the version directories under
`$HOME/.local/opt/talia`. For a source build, use `cargo uninstall talia` instead. You can also
delete `$XDG_CACHE_HOME/talia` (or `~/.cache/talia`) to clear cached TLC jars, Git dependencies
and temporary spill directories.

## Troubleshooting

- **macOS blocks `talia` as an unverified developer.** This happens when the
  archive was downloaded with a browser. Download it with `curl` instead, or
  remove the quarantine attribute from the binary:

  ```sh
  xattr -d com.apple.quarantine /path/to/talia   # remove the macOS download quarantine flag
  ```
- **Installer prints `… exists and is not a link; it was not changed, …`.** A
  regular file already exists at `$HOME/.local/bin/talia` (or
  `$TALIA_BIN_DIR/talia`), so the installer leaves it untouched, prints the
  full binary path to run directly, and exits with an error. Remove or rename
  that file, or set `TALIA_BIN_DIR` to another absolute directory, and run the
  installer again.
- **Installer stops with `… already exists and holds no talia executable; nothing was overwritten`.**
  The target version directory already exists without a valid `talia`
  executable. Remove that directory first, or set `TALIA_INSTALL_ROOT` to
  another absolute path.
- **`talia doctor` cannot find Java.** Install a Java 11 or newer runtime and
  put `java` on `PATH`, or set `TALIA_JAVA` to the executable's path.
- **TLC checksum fails.** Delete the bad cached jar from
  `$XDG_CACHE_HOME/talia` (or `~/.cache/talia`) and rerun `talia setup`, or pass
  a trusted jar with `talia setup --jar`.
- **Talia cannot find Apalache or Lean.** Set `TALIA_APALACHE` or `TALIA_LEAN`
  to the executable's full path.

See the [CLI reference](cli.md) for cache locations, environment variables,
exit codes, and command flags, or continue to
[Your first model](../learn/tutorial.md).
