# The Talia site (talia.run)

A Next.js app with Fumadocs and a static export (`out/`). The docs pages are the repository's own `docs/learn` and
`docs/reference`, read in place from `../docs`; the code highlighting is the repository's TextMate grammar,
`../editor/textmate/talia.tmLanguage.json`.

## Run it

```bash
bun install
bun run dev          # http://localhost:3000
bun run build        # out/
```

The landing page lives in `components/home/paper.tsx`. Its seven sheets and Docs share the Next router.
The dev and build scripts bundle the interactive Workbench from `../serve-ui/src`. After editing the embedded
viewer, run `bun scripts/build-workbench.ts` and refresh. To regenerate the landing page data and Workbench
recordings, run `TALIA_BIN=/path/to/talia bun run home:record`. See [the data sources](components/home/PROVENANCE.md).

## Where the Talia output on the pages comes from

Every view, diagram, check result and demo graph that the site shows is output of the real engine:

- `bun run talia:record` (needs `TALIA_BIN`, a built `talia`) records it with the CLI into `lib/recorded/` and
  `lib/demo/data/`. The pages draw their first paint from these records, so the output is in the HTML.
- The browser engine, `public/talia/talia.wasm`, is fetched only when the reader asks to edit a model (Edit, or a
  click in the code; `TALIA_LIVE` in `lib/talia-core.ts`). Then the code is editable and the engine redraws and checks
  as the reader types. A page that only shows models, and every docs diagram, never fetches it. `just site-check` in
  the Talia repo builds the file and copies it in; it is not committed.

## The checks

| Command | What it checks | Needs |
| --- | --- | --- |
| `bun run talia:check` | Each recorded text equals its file; the demo copies equal `examples/public/drafts`. Runs before every build. | nothing |
| `bun run talia:verify-wasm` | `talia.wasm` gives the recorded view, layouts and check for every recorded text. Runs before a release build. With `TALIA_LIVE` on, a build without the wasm fails. | `public/talia/talia.wasm` |
| `bun run talia:verify` | The CLI gives the recorded output, byte for byte, for every file that a recording writes. | `TALIA_BIN` |
| `bun run check-links` | Every link and source inside the built site names a file of the build, and every `#fragment` an id on its page. | `out/` |
| `bun run verify:pages` | Check a static preview against the committed records and check its links and installer. Interactive models require a separate WASM build. Never deploy this preview. | Bun and Node |
| `bun run verify` | Check the CLI reports and recordings, then build and verify the export with WASM. | `TALIA_BIN`, the wasm |
| `bun run types:check`, `bun run lint` | TypeScript and Biome. | nothing |

The docs text itself is checked in the Talia repository: every `talia` block of the `.md` docs is validated
(`tests/it/docs.rs`).

After a change of the engine, the docs models (`lib/docs-models/`), the lessons (`content/learn/`) or the demo files,
run `bun run talia:record` with the new binary and commit the records.

## Marks and fonts

- `public/brand/talia-wordmark*.svg`, `talia-mark-*.svg`, `favicon.svg` and `components/wordmark.tsx`: the Talia
  wordmark and mark, made for this project. Their terms: `TRADEMARKS.md` at the root of the repository.
- `public/brand/clairbridge-logo.svg`: the CLAIRBRIDGE logo in the footer, a copy of the public file of CLAIRBRIDGE.
  Its terms: `TRADEMARKS.md`.
- `components/icons/discord.tsx` and `components/icons/github.tsx`: the Discord and GitHub marks of the links to
  those services, from Simple Icons and svgl. They belong to Discord and GitHub, and the site uses them under each
  company's brand rules.
- Fonts: Source Serif 4, Schibsted Grotesk and JetBrains Mono, each under the SIL Open Font License 1.1. `next/font`
  downloads them from Google Fonts at build time, and the site serves them itself.
- `public/fonts/jb-mono-symbols-400.woff2` and `jb-mono-symbols-700.woff2`: 34-glyph WOFF2 subsets of upstream
  JetBrains Mono 2.304 (box-drawing, arrow, and verdict symbols omitted from Google Fonts' Latin subset), built by
  `scripts/build-mono-symbols.py` and shipped with the upstream licence in `public/fonts/OFL.txt`.
