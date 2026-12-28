if vim.g.loaded_yumark_sync then return end
vim.g.loaded_yumark_sync = true
if vim.fn.has("nvim-0.11") == 0 then
  vim.notify("Yumark の同期機能には Neovim 0.11 以降が必要です。", vim.log.levels.WARN)
  return
end

local sync = require("yumark")
vim.filetype.add({ extension = { yu = "yulang" } })
vim.api.nvim_create_user_command("YumarkPreview", sync.preview,
  { desc = "TeX を保存せずに PDF でプレビュー" })
vim.api.nvim_create_user_command("YumarkPreviewStop", function() require("yumark.pdf").stop() end,
  { desc = "PDF の更新を終了し、一時ファイルを削除" })
vim.keymap.set("n", "<Plug>(YumarkPreview)", "<Cmd>YumarkPreview<CR>")
vim.api.nvim_create_user_command("YumarkSync", function() sync.run("manual") end,
  { desc = "TeX ↔ Yumark を同期" })
vim.api.nvim_create_user_command("YumarkSyncPreview", function() sync.run("preview") end,
  { desc = "TeX ↔ Yumark の差分を確認" })
vim.keymap.set("n", "<Plug>(YumarkSync)", "<Cmd>YumarkSync<CR>")
vim.api.nvim_create_user_command("YumarkJump", sync.jump, { desc = "TeX ↔ Yumark の対応箇所へ移動" })
vim.keymap.set("n", "<Plug>(YumarkJump)", "<Cmd>YumarkJump<CR>")
vim.keymap.set("n", "<Plug>(YumarkSyncPreview)", "<Cmd>YumarkSyncPreview<CR>")
if not sync.configured then sync.setup() end
