vim.opt_local.conceallevel = 2
vim.opt_local.concealcursor = "nc"

local undo = "setlocal conceallevel< concealcursor<"
vim.b.undo_ftplugin = vim.b.undo_ftplugin and (vim.b.undo_ftplugin .. " | " .. undo) or undo
