# Set up your editor

Connect your editor's LSP client to `talia lsp` to catch errors while you edit a model. Put the
`talia` binary on your `PATH` so the editor can start the server.

Whenever you open, edit or save a file, the server points to syntax, type and name-resolution
errors. You can also jump to definitions across the model or browse the current document's
symbols. Hover to see types for states, constants, parameters, `let` bindings, binders,
functions, constructors and fields.

The server supplies semantic tokens for syntax highlighting and uses `talia fmt` for whole-file
formatting. If a name breaks the naming rules, the quick fix renames the symbol across the
project.

## Neovim

Choose the built-in client for a configuration you maintain yourself. If you use LazyVim, the
installer below manages the setup for you.

### Plain Neovim

Add the filetype and start `talia lsp` using Neovim's built-in LSP client (no
plugin required). The snippet needs Neovim 0.10 or newer:

```lua
vim.filetype.add({
  extension = {
    tal = "talia",
  },
})

vim.api.nvim_create_autocmd("FileType", {
  group = vim.api.nvim_create_augroup("talia-lsp", { clear = true }),
  pattern = "talia",
  callback = function(event)
    vim.lsp.start({
      name = "talia",
      cmd = { "talia", "lsp" },
      -- nearest talia.toml or .git, else the file's folder
      root_dir = vim.fs.root(event.buf, { "talia.toml", ".git" })
        or vim.fs.dirname(vim.api.nvim_buf_get_name(event.buf)),
    })
  end,
})
```

To format `.tal` files automatically on save, add a `BufWritePre` autocommand
that calls `vim.lsp.buf.format({ bufnr = event.buf })` for `*.tal`.

### LazyVim

From a checkout of the Talia repository, run the installer for the managed
LazyVim setup:

```sh
python3 editor/lazyvim/install.py
```

The installer sets up filetype detection and starts `talia lsp` for Talia files. It also adds
syntax highlighting without a parser download and installs TLA+ Tree-sitter conceal rules.

The installer uses `XDG_CONFIG_HOME` and `NVIM_APPNAME` to find your configuration. It
skips unchanged files and backs up versions it recognizes before replacing them. It
won't overwrite symlinks or local edits it doesn't recognize.

Restart Neovim and open a `.tal` file:

- `:set filetype? syntax?` should show `talia` for both.
- `:LspInfo` should list the `talia` client. Run `:LspRestart talia` after
  upgrading the `talia` binary.
- LazyVim formats through `talia lsp` automatically (format manually with
  `<leader>cf`, or toggle format-on-save with `<leader>uf`).

See [`editor/lazyvim/README.md`](../../editor/lazyvim/README.md) for the exact
file list and removal steps.

## Other editors

Point any LSP-capable editor at `talia lsp`:

| Setting | Value |
| --- | --- |
| Command | `talia` |
| Arguments | `lsp` |
| Transport | standard input and output |
| Files | `*.tal` (Uxntal also uses `.tal`, see the note below) |

If you edit both Uxntal and Talia, associate `*.tal` with Talia only inside your Talia
projects.

If your editor lacks LSP semantic highlighting, use the self-contained TextMate grammar in
[`editor/textmate/talia.tmLanguage.json`](../../editor/textmate/talia.tmLanguage.json). The
JSON file contains patterns for coloring code and uses `source.talia` as its `scopeName`.

This beta has no VS Code extension. You can use the grammar in a custom extension or a
highlighter such as Shiki. We test it against the parser grammar. See
[`editor/textmate/README.md`](../../editor/textmate/README.md).

## Format

An editor that sends `textDocument/formatting` to `talia lsp` gets the same formatting as
`talia fmt`. If your editor takes an external formatter instead, configure it to pipe the file
through `talia fmt`. The command reads standard input and writes standard output.

```sh
talia fmt < model.tal
```

To rewrite files in place, run `talia fmt --write .`. See
[`talia fmt`](../reference/cli.md#format).

## See the model while you type

Keep [the workbench](use-the-workbench.mdx) open beside your editor. It redraws
the model and runs a preview check each time you save.
