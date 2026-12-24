-- Keep the review separate from the user's buffers and diff settings.
local api = vim.api
local function scratch(file, text, label, close)
  local buf = api.nvim_create_buf(false, true)
  vim.bo[buf].bufhidden = "wipe"
  vim.bo[buf].swapfile = false
  api.nvim_buf_set_name(buf, ("yumark-review://%d/%s/%s"):format(buf, label, file))
  local lines = vim.split(text:gsub("\r\n", "\n"), "\n", { plain = true })
  if #lines > 1 and lines[#lines] == "" then table.remove(lines) end
  api.nvim_buf_set_lines(buf, 0, -1, false, lines)
  vim.bo[buf].filetype = file:match("%.yu$") and "yulang" or "tex"
  vim.bo[buf].modifiable = false
  vim.keymap.set("n", "<CR>", function() close(true) end, { buffer = buf, desc = "表示中の差分をすべて同期" })
  vim.keymap.set("n", "q", function() close(false) end, { buffer = buf, desc = "同期を取り消す" })
  return buf
end

return function(plan, accept)
  local files = vim.tbl_filter(function(file) return type(file.after) == "string" end, plan.files)
  if #files == 0 then
    vim.ui.select({ "同期", "キャンセル" }, { prompt = "対応表または補助ファイルを更新" },
      function(value) accept(value == "同期") end)
    return
  end
  local origin, windows, finished = api.nvim_get_current_win(), {}, false
  local group = api.nvim_create_augroup("YumarkDiff", { clear = true })
  local function close(apply)
    if finished then return end
    finished = true
    api.nvim_del_augroup_by_id(group)
    if api.nvim_win_is_valid(origin) then api.nvim_set_current_win(origin) end
    -- Only close our own windows if they still show our review.
    for win, buf in pairs(windows) do
      if api.nvim_win_is_valid(win) and api.nvim_win_get_buf(win) == buf then
        pcall(api.nvim_win_close, win, false)
      end
    end
    accept(apply)
  end

  for i, file in ipairs(files) do
    local left = scratch(file.path, file.before, "保存済み", close)
    local right = scratch(file.path, file.after, "同期後", close)
    vim.cmd.tabnew()
    for _, buf in ipairs({ left, right }) do
      if buf == right then vim.cmd("rightbelow vsplit") end
      local win = api.nvim_get_current_win()
      windows[win] = buf
      api.nvim_win_set_buf(win, buf)
      vim.cmd.diffthis()
      local label = buf == left and "保存済み" or "同期後"
      vim.wo[win].winbar = (" %d/%d  %s  %s   %%= Enter 同期   q 取消 "):format(
        i, #files, label, file.path:gsub("%%", "%%%%"))
      api.nvim_create_autocmd("BufWipeout", {
        group = group, buffer = buf, once = true,
        callback = function() vim.schedule(function() close(false) end) end,
      })
    end
    vim.cmd("silent! normal! gg0")
    vim.cmd("silent! normal! ]c")
  end
end
