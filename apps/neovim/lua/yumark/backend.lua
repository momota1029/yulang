-- A local, one-request helper shared with VS Code and the Yulang LSP.
local M = {}
local api, uv = vim.api, vim.uv
local windows = vim.fn.has("win32") == 1

function M.server(config)
  local explicit = config.server or vim.env.FUZUKUE_SYNC_SERVER
  if explicit and explicit ~= "" then
    local absolute = windows and (explicit:match("^%a:[/\\]") or explicit:match("^\\\\"))
      or (not windows and explicit:sub(1, 1) == "/")
    if absolute and vim.fn.executable(explicit) == 1 then return explicit end
    return nil
  end
  local exe = "fuzukue-v3-server" .. (windows and ".exe" or "")
  local home = uv.os_homedir()
  local locations = {
    vim.fs.joinpath(home, "Applications/Fuzukue v3.app/Contents/MacOS", exe),
    vim.fs.joinpath(home, ".local/bin", exe),
  }
  if windows and vim.env.LOCALAPPDATA then
    table.insert(locations, 1, vim.fs.joinpath(vim.env.LOCALAPPDATA,
      "Programs/Fuzukue-v3/data/target/release", exe))
  end
  local link = uv.fs_realpath(vim.fs.joinpath(home, ".local/bin/fuzukue"))
  if link and link:match("/scripts/start%-v3%-linux%.sh$") then
    table.insert(locations, vim.fs.joinpath(vim.fs.dirname(vim.fs.dirname(link)), "linux", exe))
  end
  for _, file in ipairs(locations) do
    if vim.fn.executable(file) == 1 then return file end
  end
end

function M.target(buf, config)
  if not api.nvim_buf_is_loaded(buf) or vim.bo[buf].buftype ~= "" then return end
  local file = api.nvim_buf_get_name(buf)
  local ext = file:lower():match("%.([^./]+)$")
  if ext ~= "tex" and ext ~= "yu" then return end
  local root = config.root
  if type(root) == "function" then root = root(file) end
  local cwd = vim.fn.getcwd()
  root = root or vim.fs.root(file, { ".git", "FUZUKUE.md" })
    or (vim.fs.relpath(cwd, file) and cwd) or vim.fs.dirname(file)
  root = vim.fs.abspath(root)
  local path = vim.fs.relpath(root, file)
  -- :cd can resolve a symlink in the workspace before Neovim gives us
  -- the absolute buffer name (including /var -> /private/var on macOS).
  if not path then
    local base, name = uv.fs_realpath(root), uv.fs_realpath(file)
    if base and name then root, path = base, vim.fs.relpath(base, name) end
  end
  if path then return { root = root, path = path:gsub("\\", "/") } end
end

function M.call(server, request, done)
  local ok, err = pcall(vim.system, { server, "--tex-sync", "--json" }, {
    stdin = vim.json.encode(request), text = true,
  }, vim.schedule_wrap(function(result)
    if result.code ~= 0 then
      done(nil, "Fuzukue を双方向同期に対応した版に更新してください。")
      return
    end
    local valid, response = pcall(vim.json.decode, result.stdout or "")
    if not valid or type(response) ~= "table" or not response.status then
      done(nil, "同期結果を読み取れません。")
    elseif response.error then
      done(nil, response.error)
    else
      done(response)
    end
  end))
  if not ok then done(nil, tostring(err)) end
end

function M.key(path)
  local full = vim.fs.normalize(uv.fs_realpath(path) or path, { expand_env = false })
  return windows and full:lower() or full
end

-- Read the current buffers, not just the initiating one. A split section
-- or the opposite side can be modified while the diff tab is open.
function M.buffers(root, plan, changed_only)
  local paths, found = {}, {}
  for _, file in ipairs(plan.files) do
    paths[M.key(vim.fs.joinpath(root, file.path))] = file.path
  end
  if not changed_only then
    for _, file in ipairs(plan.inputs) do
      paths[M.key(vim.fs.joinpath(root, file))] = file
    end
  end
  for _, buf in ipairs(api.nvim_list_bufs()) do
    if api.nvim_buf_is_loaded(buf) and vim.bo[buf].buftype == "" then
      local path = paths[M.key(api.nvim_buf_get_name(buf))]
      if path then found[buf] = path end
    end
  end
  return found
end

function M.dirty(root, plan)
  for buf, file in pairs(M.buffers(root, plan, false)) do
    if vim.bo[buf].modified then return file end
  end
end

function M.reload(root, plan)
  for buf in pairs(M.buffers(root, plan, true)) do
    if not vim.bo[buf].modified then
      local old = vim.bo[buf].autoread
      vim.bo[buf].autoread = true
      pcall(vim.cmd.checktime, tostring(buf))
      if api.nvim_buf_is_valid(buf) then vim.bo[buf].autoread = old end
    end
  end
end

return M
