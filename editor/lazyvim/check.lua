local root = assert(arg[1], "Pass the staged Neovim config directory")
local query_parser = assert(arg[2], "Pass the installed query.so path")

local plugins = dofile(root .. "/lua/plugins/tlaplus.lua")
assert(plugins[1][1] == "nvim-treesitter/nvim-treesitter")
assert(vim.deep_equal(plugins[1].opts.ensure_installed, { "tlaplus" }))

vim.cmd.enew()
vim.wo.conceallevel = 0
vim.wo.concealcursor = ""
vim.b.undo_ftplugin = "let b:talia_undo_check = 1"
dofile(root .. "/after/ftplugin/tla.lua")
assert(vim.wo.conceallevel == 2)
assert(vim.wo.concealcursor == "nc")
assert(vim.b.undo_ftplugin:find("talia_undo_check", 1, true))
vim.cmd(vim.b.undo_ftplugin)
assert(vim.b.tal_undo_check == 1)

local query = table.concat(vim.fn.readfile(root .. "/after/queries/tlaplus/highlights.scm"), "\n")
assert(query:match("^; extends"))
vim.treesitter.language.add("query", { path = query_parser })
local parser = vim.treesitter.get_string_parser(query, "query")
assert(not parser:parse()[1]:root():has_error(), "Invalid query syntax")
print("Lua config loaded; local conceal settings and undo checked; query grammar parsed.")
print("TLA+ node matching and visual rendering still require the tlaplus parser.")
