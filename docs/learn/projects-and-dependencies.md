# Projects and dependencies

A standalone `.tal` file needs no project. Add a `talia.toml` manifest when you want imports to
share a root across directories or when you want to use models from Git repositories.

We'll start with an orders project, split its actions into a separate module and add a
dependency that other people can fetch at the same version.

## Start a project

```sh
talia init orders
```

`talia init` creates `talia.toml` and a starter `model.tal` without overwriting existing
files. Outside a Git worktree, it also runs `git init` and creates `.gitignore`.

```toml
[project]
name = "orders"
minimum-talia-version = "0.7.0"
```

Talia won't load the project if your installed version is older than
`minimum-talia-version`.

## Split a model across files

Each `.tal` file is a module. Talia starts at the entry file and follows `use` declarations
recursively, loading only files it reaches. In this layout, `model.tal` is the entry file.

```text
orders/
  talia.toml
  model.tal
  state.tal
  actions/
    advance.tal
```

To import the state and the action into `model.tal`, write their paths from the project root.
Use `/` between directories and omit `.tal`.

```talia fragment
# Import every name from state.tal unqualified.
use state *
# Import advance unqualified, and every name under advance_actions.<name>.
use actions/advance as advance_actions { advance }
```

Talia looks for `talia.toml` starting in the entry file's directory and working up the
directory tree. The first directory with a manifest becomes the project root. If none
has one, Talia uses the entry file's directory.

All loaded files form one model, with at most one `init` and one `step`. See
[Modules, imports, and visibility](../reference/modules-and-refinement.md#modules-imports-and-visibility).

## Add a dependency

To reuse a module from another project, add its Git repository as a dependency. The repository
needs its own `talia.toml`. Git uses your usual credentials, so the repository can be private.

```sh
talia add https://example.com/specs/zseq.git@v1.2.0
```

The version is a semver tag or a commit hash, and without a version, `add`
selects the highest semver tag. `add` writes the dependency into the `[dependencies]` table of
`talia.toml`:

```toml
[project]
name = "orders"
minimum-talia-version = "0.7.0"

[dependencies]
# the key is the name in the dependency's own talia.toml
zseq = { git = "https://example.com/specs/zseq.git", version = "v1.2.0" }
```

Then import the dependency by its project name:

```talia fragment
use zseq/rotate
```

## Which files to commit

Commit `talia.toml` and `talia.lock` together so anyone checking out the project gets the same
revision of each dependency.

| File | What it holds | Who edits it |
| --- | --- | --- |
| `talia.toml` | The dependencies that you asked for. | You, or `talia add`. `add` keeps your comments and layout. |
| `talia.lock` | The exact commit and content hash of every package. | Talia. |

If the files disagree, run `talia tidy`. It removes direct dependencies that no file imports
with `use`, resolves the remaining dependencies and rewrites `talia.lock` to match
`talia.toml`.

Since `talia tidy` never adds a dependency, follow the command in the error message if an
import is missing.

```text
zseq is not a dependency; run talia add <git-url>
```

## How versions are chosen

For each package, Talia uses the highest version requested anywhere in the dependency graph. If
your project asks for `zseq` `v1.2.0` and a dependency asks for `zseq` `v1.3.0`, both get
`v1.3.0`.

Talia reports an error if the same name refers to different Git URLs or different commits. It
also rejects a commit and a semver version for the same name.

Your lockfile can include packages you can't import directly. For example,
if `zseq` depends on `zlist`, both appear in `talia.lock`.

Before writing `use zlist/...`, add that package to your own `[dependencies]`
table. If you try to import it first, the error gives the URL to pass to
`talia add`.

Only `pub` declarations in a Git dependency are visible to your project or to
another dependency. Files inside one dependency still see all of each other's
declarations, just as files inside your root project do.

An unqualified `use` path inside a dependency resolves from that dependency's
own package root. A path whose first segment names another locked dependency
crosses into that package.

## On an offline machine

Run `talia check` once while online to fill the cache. After that, `talia check`,
`talia compile` and the language server read the cache. If a locked commit is
missing from the cache, they fetch that exact commit, and they never change a
version. On an offline machine, that fetch fails with an error that names the
dependency and the commit.

See [Git dependencies](../reference/cli.md#git-dependencies) for the details.
