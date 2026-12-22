return {
  {
    "neovim/nvim-lspconfig",
    init = function()
      vim.api.nvim_create_autocmd("FileType", {
        group = vim.api.nvim_create_augroup("talia-lsp", { clear = true }),
        pattern = "talia",
        callback = function(event)
          vim.lsp.start({
            name = "talia",
            cmd = { "talia", "lsp" },
            root_dir = vim.fs.root(event.buf, { ".git" }) or vim.fs.dirname(vim.api.nvim_buf_get_name(event.buf)),
          })
        end,
      })
    end,
  },
}
