-- Optional, enable with vim.lsp.enable("yulang"). The native plugin
-- handles synchronization, so don't also offer a second sync code lens.
return {
  cmd = { "yulang-lsp" },
  filetypes = { "yulang" },
  root_markers = { "FUZUKUE.md", ".git" },
  init_options = { manuscriptSync = false },
}
