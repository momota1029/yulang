local api = vim.api
local backend, watch = require("yumark.backend"), require("yumark.watch")
local M = {}
local defaults = { on_save = false, follow = "update", open_on_create = true }
local config, busy, pending, seen = vim.deepcopy(defaults), false, {}, {}

local function note(text, level)
  vim.notify(text, level or vim.log.levels.INFO, { title = "Yumark" })
end

local function observe(buf)
  if config.follow ~= "off" then M.run("follow", buf) end
end

local function choose(conflicts, index, choices, done)
  local item = conflicts[index]
  if not item then done(true); return end
  local left = item.left:match("[^\n]*$") or ""
  local right = item.right:match("^[^\n]*") or ""
  vim.ui.select({ "tex", "yumark" }, {
    prompt = ("競合 %d/%d　残す変更を選択"):format(index, #conflicts),
    format_item = function(key)
      local text = item[key] == "" and "削除" or item[key]
      return (key == "tex" and "TeX" or "Yumark") .. "  " .. left .. "【" .. text .. "】" .. right
    end,
  }, function(key)
    if not key then done(false); return end
    table.insert(choices, key)
    vim.schedule(function() choose(conflicts, index + 1, choices, done) end)
  end)
end

function M.run(mode, buf)
  buf = buf or api.nvim_get_current_buf()
  local following, saving = mode == "follow", mode == "save"
  local automatic = following or saving
  local request = backend.target(buf, config)
  if not request then
    if not automatic then note("作業フォルダ内の .tex または .yu を開いてください。", vim.log.levels.WARN) end
    return
  end
  if busy then
    -- Focus changes can start a short background check just as the
    -- user invokes a command. Always give the explicit operation priority.
    if not automatic and (busy == "follow" or busy == "save") then
      pending[buf] = mode
    elseif not automatic then
      note("別の同期が進行中です。")
    elseif not pending[buf] or (saving and pending[buf] == "follow") then
      pending[buf] = mode
    end
    return
  end
  local server = backend.server(config)
  if not server then
    if not automatic then note("FUZUKUE_SYNC_SERVER に fuzukue-v3-server の絶対パスを指定してください。", vim.log.levels.ERROR) end
    return
  end
  busy = mode
  local settings = config
  local root, file = request.root, request.path
  local function finish(err)
    busy = false
    if err then note(err, vim.log.levels.WARN) end
    local n, next_mode = next(pending)
    for candidate, kind in pairs(pending) do
      if kind ~= "follow" and kind ~= "save" then n, next_mode = candidate, kind; break end
    end
    if n then
      pending[n] = nil
      vim.schedule(function() M.run(next_mode, n) end)
    end
  end
  local function guard(plan)
    local current = backend.target(buf, config)
    if not current or current.root ~= root or current.path ~= file then
      finish("原稿が閉じられたか移動しました。")
      return false
    end
    local dirty = backend.dirty(root, plan)
    if dirty then
      finish("未保存の変更を残しました。保存後に :YumarkSync で同期できます。 " .. dirty)
      return false
    end
    return true
  end
  local function applied(reply, err)
    if not reply or reply.status ~= "applied" then finish(err or "原稿が変更されました。再度同期してください。"); return end
    backend.reload(root, reply)
    local names, created = {}, false
    for _, f in ipairs(reply.files) do
      if f.path:match("%.yu$") or f.path:lower():match("%.tex$") then table.insert(names, f.path) end
      if f.path == reply.draft and f.new then created = true end
    end
    finish()
    if config.follow ~= "off" then watch.later(buf, observe) end
    if created and config.open_on_create and not automatic and api.nvim_get_current_buf() == buf then
      vim.cmd({ cmd = "vsplit", args = { vim.fs.joinpath(root, reply.draft) }, mods = { split = "belowright" } })
    end
    local what = #names > 0 and table.concat(names, "、") or "対応表"
    local pending_changes = reply.outgoing and "  自分の変更は :YumarkSync で TeX に反映" or ""
    note((following and "TeX の変更を反映  " or "同期完了  ") .. what .. pending_changes)
    api.nvim_exec_autocmds("User", { pattern = "YumarkSynced",
      data = { root = root, files = names, backup = reply.backup, mode = mode } })
  end
  local function planned(plan, err)
    if automatic and settings ~= config then finish(); return end
    if not plan then finish(err); return end
    if plan.status == "clean" then
      if not automatic then note("TeX と Yumark は同期済みです。") end
      finish()
      return
    end
    if not guard(plan) then return end
    request.ticket = plan.ticket
    if plan.status == "conflict" then
      if automatic then finish("同じ箇所が変更されました。:YumarkSync で残す変更を選べます。"); return end
      choose(plan.conflicts, 1, request.choices, function(resolved)
        if resolved then backend.call(server, request, planned) else finish() end
      end)
      return
    end
    if plan.status ~= "ready" or not plan.plan then finish("同期内容を確認できません。"); return end
    local function accept(ok)
      if not ok then finish(); return end
      if not guard(plan) then return end
      request.action, request.plan = "apply", plan.plan
      backend.call(server, request, applied)
    end
    if mode == "preview" then require("yumark.preview")(plan, accept) else accept(true) end
  end
  request.choices = {}
  if automatic then
    request.action = "status"
    backend.call(server, request, function(status, err)
      if settings ~= config or not api.nvim_buf_is_loaded(buf) then finish(); return end
      if not status then finish(err); return end
      if status.status == "unpaired" then finish(); return end
      if status.status ~= "tracked" then finish("対応表を確認できません。"); return end
      if config.follow ~= "off" then watch.listen(buf, root, status.inputs, observe) end
      if following then
        local key = backend.key(vim.fs.joinpath(root, status.draft))
        if #status.changed + #status.missing == 0 then seen[key] = nil; finish(); return end
        if status.version == seen[key] then finish(); return end
        seen[key] = status.version
        if config.follow ~= "update" or #status.missing > 0 then
          finish("TeX に変更があります。:YumarkSyncPreview で差分を確認できます。")
          return
        end
      end
      if not guard(status) then return end
      request.action, request.paired_only = "plan", true
      if following then request.follow = status.version end
      backend.call(server, request, planned)
    end)
  else
    backend.call(server, request, planned)
  end
end

function M.preview()
  require("yumark.pdf").start(config)
end

function M.setup(options)
  require("yumark.pdf").stop()
  M.configured = true
  config = vim.tbl_extend("force", defaults, options or {})
  assert(vim.tbl_contains({ "update", "notify", "off" }, config.follow), "Invalid Yumark follow setting")
  watch.clear()
  pending, seen = {}, {}
  local group = api.nvim_create_augroup("YumarkSync", { clear = true })
  if config.on_save then
    api.nvim_create_autocmd("BufWritePost", {
      group = group, callback = function(ev) M.run("save", ev.buf) end,
    })
  end
  if config.follow ~= "off" then
    api.nvim_create_autocmd({ "BufReadPost", "FocusGained" }, {
      group = group, callback = function(ev)
        if backend.target(ev.buf, config) then watch.later(ev.buf, observe) end
      end,
    })
    api.nvim_create_autocmd("BufUnload", {
      group = group, callback = function(ev)
        watch.drop(ev.buf)
        pending[ev.buf] = nil
      end,
    })
    api.nvim_create_autocmd("VimLeavePre", { group = group, callback = watch.clear })
    for _, buf in ipairs(api.nvim_list_bufs()) do
      if backend.target(buf, config) then watch.later(buf, observe) end
    end
  end
end

function M.click()
  vim.schedule(function() M.run("manual") end)
end

return M
