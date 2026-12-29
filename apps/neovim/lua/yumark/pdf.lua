-- One read-only PDF session. The file is private to this Neovim process. A
-- save on any current input updates the same PDF without reopening a viewer.
local api, uv = vim.api, vim.uv
local backend = require("yumark.backend")
local M, active = {}, nil
local function note(msg)
  vim.notify(msg, vim.log.levels.WARN, { title = "Yumark" })
end

local function buffers(root)
  local changed = vim.empty_dict()
  local allowed = { tex = true, inc = true, sty = true, cls = true, def = true, bib = true }
  for _, buf in ipairs(api.nvim_list_bufs()) do
    if api.nvim_buf_is_loaded(buf) and vim.bo[buf].modified and vim.bo[buf].buftype == "" then
      local file = api.nvim_buf_get_name(buf)
      local path = vim.fs.relpath(root, file)
      local ext = file:lower():match("%.([^./]+)$")
      if path and allowed[ext] and uv.fs_stat(file) then
        path = path:gsub("\\", "/")
        if not ("/" .. path):find("/.", 1, true) then
          local text = table.concat(api.nvim_buf_get_lines(buf, 0, -1, true), "\n")
          changed[path] = text .. (vim.bo[buf].endofline and "\n" or "")
        end
      end
    end
  end
  return changed
end

function M.stop()
  if not active then return end
  local session = active
  active = nil
  api.nvim_del_augroup_by_id(session.group)
  uv.fs_unlink(session.file)
  uv.fs_unlink(session.file .. ".next")
  uv.fs_rmdir(session.temp)
end

local function show(session, reply, open)
  local bytes = vim.base64.decode(reply.pdf)
  assert(bytes:sub(1, 5) == "%PDF-", "PDF を取得できません")
  local next_file = session.file .. ".next"
  local f = assert(uv.fs_open(next_file, "w", 384))
  local count, err = uv.fs_write(f, bytes, 0)
  uv.fs_close(f)
  assert(count == #bytes, err or "PDF を保存できません")
  assert(uv.fs_rename(next_file, session.file))
  session.inputs = {}
  for _, file in ipairs(reply.inputs) do
    session.inputs[backend.key(vim.fs.joinpath(session.root, file))] = true
  end
  local warnings = {}
  if reply.pending > 0 then table.insert(warnings, ("変換保留 %d 件"):format(reply.pending)) end
  if reply.raw > 0 then table.insert(warnings, ("未変換の数式 %d 件"):format(reply.raw)) end
  if (reply.literal_commands or 0) > 0 then
    table.insert(warnings, ("本文に残った TeX 命令 %d 件"):format(reply.literal_commands))
  end
  if #warnings > 0 then note(table.concat(warnings, "、")) end
  if open or not session.opened then
    local _, error_message = (session.viewer or vim.ui.open)(session.file)
    if error_message then note(tostring(error_message)) end
    session.opened = not error_message
  end
  api.nvim_exec_autocmds("User", { pattern = "YumarkPreviewUpdated", data = {
    path = session.file, entry = reply.entry, pending = reply.pending, raw = reply.raw,
    literal_commands = reply.literal_commands,
  } })
end

local function build(session, open)
  if session.busy then
    session.queued = session.queued or open
    return
  end
  session.busy = true
  local request = { action = "preview", format = "pdf", buffers = buffers(session.root),
    root = session.root, path = session.path }
  backend.call(session.server, request, function(reply, err)
    if active ~= session then return end
    session.busy = false
    if session.queued ~= nil then
      local queued = session.queued
      session.queued = nil
      build(session, open or queued)
    elseif err then
      note(err)
    elseif reply.status ~= "preview" or not reply.pdf then
      note("TeX プレビューに対応した Fuzukue が必要です。")
    else
      local ok, why = pcall(show, session, reply, open)
      if not ok then note(tostring(why)) end
    end
  end)
end

function M.start(config)
  local request = backend.target(api.nvim_get_current_buf(), config)
  if not request or not request.path:lower():match("%.tex$") then
    note("作業フォルダ内の .tex を開いてください。")
    return
  end
  local server = backend.server(config)
  if not server then note("Fuzukue v3 が見つかりません。"); return end
  if active and active.path == request.path and active.root == request.root then
    build(active, true)
    return
  end
  M.stop()
  local temp = vim.fn.tempname()
  if not uv.fs_mkdir(temp, 448) then note("プレビュー用フォルダを作成できません。"); return end
  local group = api.nvim_create_augroup("YumarkPaper", { clear = true })
  local session = { root = request.root, path = request.path, server = server, group = group,
    temp = temp, file = vim.fs.joinpath(temp, "Yumark.pdf"), viewer = config.preview_open }
  active = session
  api.nvim_create_autocmd({ "BufWritePost", "FileChangedShellPost" }, {
    group = group, callback = function(ev)
      if not session.inputs or session.inputs[backend.key(ev.file)] then build(session, false) end
    end,
  })
  api.nvim_create_autocmd("VimLeavePre", { group = group, callback = M.stop })
  build(session, true)
end

return M
