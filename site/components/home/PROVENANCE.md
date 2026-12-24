# The specimens of the home page's commands

`commands-data.json` is a record of Talia's output: `scripts/record-home-commands.ts` makes it (`bun run
talia:record`), and `bun run talia:verify` fails when the binary gives another text. The page shows only what the
record holds. Each cut below is made by that script, and the page says that the text is cut.

`handshake.tal` is the text of the record `lib/recorded/home-handshake.json`: `lib/docs-models/tcp.tal` with the goal
`both_established` and its spec before it (`lib/home-handshake-goal.ts`).

| Specimen | Command | What the record keeps |
| --- | --- | --- |
| `check` | `talia check handshake.tal --deterministic --max-states 100000 --max-millis 10000` | Standard output from the line of the spec `handshake` to the line "trace replayed". The lines of the model's own specs, which the run does not reach, are cut. |
| `lsp` | `talia lsp`, with two files opened | Lines 89 to 98 of `tcp.tal` with `= True` on line 96 changed to `= 3`; the place and message of the one diagnostic of that file; the answer to `textDocument/hover` on `after` in line 92 of the file as it is. |
| `mcp` | `talia mcp handshake.tal`, one `tools/call` of `check` with a time limit of 5 seconds | The arguments of the call. Of the answer: the format, the selection, and of the job of the goal its property, scenario, result, expected result, `matched` and reason, each as the tool gave it. Left out: the counts of states and transitions and the trace. This example uses only a time limit, so these can change from run to run. |
| `compile` | `talia compile tcp.tal --out comp --module tcp` | Its one line of output; nine lines of the module from the action `active_open`; of the config of `inv` in the scenario `aptcp` the first line, the constants that the scenario sets and the invariants; the names of the files in the output folder. |
| `init, fmt` | `talia init proj` | Its one line of output with the folder's path cut to its name, and the two Talia files of the new project, the project file and the starter model. The record is the case of a new folder that is in no Git repository: there `talia init` also runs `git init` and writes `.gitignore`, which the specimen does not show. |

## The interactive examples

Run `TALIA_BIN=/path/to/talia bun run home:record` from `site/` to refresh these examples.

- `scripts/record-home-atlas.ts` records the model graphs, photo traces, and handshake in `atlas-data.json`.
  The downloadable sources live in `public/models/`. Edit the search, review, and photo pairs there. The other
  files are copies of the models named in the script. The sequence diagram uses the checked handshake above.
- `scripts/record-workbench.ts` runs the local CLI and saves the models, reports, layouts, and reachable steps in
  `lib/recorded/workbench/`. The embedded Workbench renders those records with the components in `serve-ui/src/`.
  `scripts/build-workbench.ts` checks the graph counts and layouts and bundles the viewer for the static export.
