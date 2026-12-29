-- Optional, enable with vim.lsp.enable("yuami"). The native plugin
-- handles synchronization, so don't also offer a second sync code lens.
return {
  cmd = { "yuami-lsp" },
  filetypes = { "yulang", "yuami" },
  root_markers = { "FUZUKUE.md", ".git" },
  init_options = { manuscriptSync = false },
}
