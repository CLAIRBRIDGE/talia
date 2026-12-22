# TLA+ and Talia highlighting for LazyVim

This configuration adds Talia highlighting and TLA+ Tree-sitter support. Both use the existing colour scheme.

For other editors and for syntax highlighters (Shiki, GitHub Linguist), see the TextMate grammar in `../textmate/`.

## Install

Run the installer from the repository root.

```sh
python3 editor/lazyvim/install.py
```

The installer manages eight files under your Neovim config directory. It respects `XDG_CONFIG_HOME` and `NVIM_APPNAME` and skips identical installed files. It can update recognized previous versions of `after/syntax/talia.vim`, `ftdetect/talia.lua`, and `ftplugin/talia.lua`, identified by exact SHA-256, after saving sibling `.backup-<hash>` files. It refuses unrecognized modifications and symbolic-link targets. The configuration includes the `.tal` extension, current modeling syntax, and language-server launcher.

Restart LazyVim and open a `.tal` file. Talia highlighting requires no parser download. `:set filetype? syntax?` should show `talia` for both.

## Talia language server

The installed `lua/plugins/talia-lsp.lua` starts `talia lsp` for each Talia buffer and reuses the client at the Git root. The `talia` binary must be on `PATH`; from a source checkout, install it with `cargo install --path . --locked` or replace the snippet's `cmd` with an absolute binary path.

The server provides live parse/type diagnostics on open, change and save (with exact spans, and related locations such as the first declaration of a duplicate name), hover types for states, constants, parameters, `let` bindings, binders, fn signatures, constructors and fields, go to definition for the same names across the files of a multi-file model, and document symbols. It uses full-document synchronization and UTF-16 LSP positions. For an open model, it checks that file with every parseable `.tal` sibling in the same directory whose filename stem starts with the model's stem and which declares a `spec` or `scenario`. Opening such a companion directly selects the longest sibling stem that contains model declarations, so navigation and checking use the same bundle from either file.

After opening a `.tal` file, `:LspInfo` should list the `talia` client. Use `:LspRestart talia` after rebuilding or replacing the binary.

This integration explicitly associates `.tal` with Talia. Other languages, including Uxntal, also use that extension; users editing both need a project-specific filetype override. Generated `.tla` files keep their existing TLA+ association. The old `.talia` source extension is superseded.

For `.tla` files, LazyVim's Tree-sitter setup should install the parser automatically; if needed, run:

```vim
:TSInstall tlaplus
```

Reopen a `.tla` file. The filetype should be `tla`, with the `tlaplus` parser. `:Inspect` shows the highlight capture under the cursor, and `:InspectTree` shows the parsed tree.

## Formatting

The language server offers `textDocument/formatting` and answers with the same formatter as `talia fmt` (`format_checked`), run on the text of the buffer, saved or not. The answer is one edit that replaces the whole document, or no edit when the text is already formatted. A buffer that does not parse gets no edit and no error message; the parse error is already in the diagnostics. Range formatting is not offered. The request's options (tab size, spaces or tabs) are ignored, because `talia fmt` has one style.

LazyVim needs no extra configuration. Its format-on-save uses a conform formatter when one is set for the filetype and otherwise the language server's formatting, and Talia has no conform formatter. Format the buffer by hand with `<leader>cf`; `<leader>uf` toggles format-on-save. Outside LazyVim, call `vim.lsp.buf.format()` from a `BufWritePre` autocommand for `*.tal`. Restart the client with `:LspRestart talia` after replacing the binary, so that it advertises the capability.

## Talia highlighting

Talia has its own filetype. Its syntax file extends the Gleam syntax shipped with Neovim and adds the modeling keywords:

| Syntax | Theme highlight group |
| --- | --- |
| `state` and type names | `Type` |
| `param` and its declared name | `Type` and `Identifier` |
| `action`, `init`, `step` | `Keyword` |
| Action names and ordinary calls | `Function` |
| `require` | `Conditional` |
| `next`, `eventually`, `always` | `Special` |
| `invariant`, `temporal`, `reach`, `assume`, `spec` | `PreProc` |
| Property and specification names | `Title` |
| `scenario` and its declared name | `PreProc` and `Title` |
| Spec clauses `allow`, `expect`, `run` | `Keyword` |
| `fair`, `strong` | `Special` |
| Expectation constructors (`Holds`, `Counterexample`, `Witness`, `Unreachable`) | `Type`, like other constructor values |
| `choose`, `in` | `Repeat` |
| `True`, `False` | `Boolean` |
| `->` | `Operator` |
| `\|` binding separator | `Keyword` |
| `=>` implication and `<=>` equivalence | `Conditional` |
| `[workers]` index domain after a declared state name | `Type` |
| `..` inclusive range, including inside an index domain | `Operator` |
| `\|->` map-from-keys arrow | `Special` |
| `all`, `any` quantifiers | `Repeat` |
| `'` on a primed write | `Operator` |

The exact colours come from the active theme. Strings and comments retain their existing highlighting. The filetype also sets two-space indentation and `#` comments.

This is lexical highlighting, not parsing, type checking, or semantic validation. The installed Gleam Tree-sitter parser reports errors on Talia's modeling constructs, so Talia does not register itself as Gleam or use that parser. It also does not opt into Gleam's compiler or formatter configuration.

The Talia files are:

- `ftdetect/talia.lua`
- `ftplugin/talia.lua`
- `syntax/talia.vim`
- `after/syntax/talia.vim`

Remove these four files to remove the Talia customization. The `after/syntax` file adds binding-separator, implication, and fixed-domain rules after the base highlighting has loaded. The separator rule excludes `||` and `|->`, which retain their own highlighting. The initializer uses `Special`; actual colors depend on the theme. Saved `.backup-<hash>` files are not loaded as syntax files and may be retained for rollback.

## TLA+ symbol display

The additional queries extend the existing highlighting and conceal only parsed operator nodes. They display conjunction, disjunction, membership, quantifiers, implication, always, and eventually as mathematical symbols. The file's source remains unchanged.

The TLA+ filetype sets `conceallevel=2` and `concealcursor=nc`. Symbols stay concealed in normal and command-line mode; the current line shows its source spelling in insert and visual mode. With the standard LazyVim mapping, `<leader>uc` toggles conceal. `:setlocal conceallevel=0` also restores the source display.

The TLA+ files are:

- `lua/plugins/tlaplus.lua`
- `after/ftplugin/tla.lua`
- `after/queries/tlaplus/highlights.scm`

To remove the TLA+ customization, remove those three files. Removing the parser itself is optional and can be done through `:TSUninstall tlaplus`.

## Checking the configuration

`check-talia.lua` loads the selected configuration in headless Neovim. It checks
filetype detection, syntax highlighting in [Simple](../../examples/public/drafts/simple.tal),
and tokens inside comments. It also checks that `.gleam` and `.tla` files keep their
own filetypes.

`check.lua` checks the TLA+ queries, conceal options and preservation of an existing
filetype undo command.

## Why Simple still looks dense

The [public Simple source](../../examples/public/upstream/Simple.tla) contains the small PlusCal algorithm from which its explicit TLA+ actions were generated:

```text
process (proc \in 0..N-1) {
  a: x[self] := 1;
  b: y[self] := x[(self-1) % N]
}
```

Every process first publishes one, then reads its predecessor. Labels `a` and `b` define separate atomic steps, so another process can act between them. The generated `pc` map records which step each process will take next.

`PCorrect` says that when all processes have finished, at least one observation is one. `TypeOK` and `Inv` add checks; the temporal formulas specify allowed behaviors and a possible termination property. Highlighting makes these parts easier to locate but does not remove the need to understand them.

Sources: [Tree-sitter TLA+](https://github.com/tlaplus-community/tree-sitter-tlaplus), [LazyVim Tree-sitter setup](https://www.lazyvim.org/plugins/treesitter), and [Neovim Tree-sitter conceal](https://neovim.io/doc/user/treesitter.html#treesitter-highlight-conceal).
