-- Observe directories, not individual inodes. A Git checkout and most
-- editors save files by renaming them. Coalesce a burst into one check.
local api, uv = vim.api, vim.uv
local M = {}
local watches, timers, subscriptions = {}, {}, {}
local function stop(handle)
  if handle and not handle:is_closing() then handle:stop(); handle:close() end
end

function M.drop(buf)
  stop(timers[buf])
  timers[buf] = nil
  for _, handle in ipairs(watches[buf] or {}) do stop(handle) end
  watches[buf] = nil
  subscriptions[buf] = nil
end

function M.clear()
  for buf in pairs(watches) do M.drop(buf) end
  for buf in pairs(timers) do M.drop(buf) end
end

function M.later(buf, callback)
  stop(timers[buf])
  local timer = uv.new_timer()
  if not timer then return end
  timers[buf] = timer
  timer:start(600, 0, vim.schedule_wrap(function()
    if timers[buf] ~= timer then return end
    stop(timer)
    timers[buf] = nil
    if api.nvim_buf_is_loaded(buf) then callback(buf) end
  end))
end

function M.listen(buf, root, files, callback)
  if not api.nvim_buf_is_loaded(buf) then return end
  local dirs, next_set, existing, targets = {}, {}, {}, {}
  for _, path in ipairs(files) do
    -- libuv cannot subscribe to a directory until it exists. Follow
    -- the first missing component and descend on the next observation.
    local dir = root
    local file = vim.fs.basename(path)
    for part in path:gmatch("([^/]+)/") do
      if part == "." or part == ".." then break end
      local child = vim.fs.joinpath(dir, part)
      if existing[child] == nil then
        local stat = uv.fs_lstat(child)
        existing[child] = stat ~= nil and stat.type == "directory"
      end
      if not existing[child] then file = part; break end
      dir = child
    end
    dirs[dir] = dirs[dir] or {}
    dirs[dir][file:lower()] = true
    table.insert(targets, vim.fs.joinpath(dir, file))
  end
  local subscription = table.concat(targets, "\0")
  if subscriptions[buf] == subscription then return end
  subscriptions[buf] = subscription
  for dir, names in pairs(dirs) do
    local handle = uv.new_fs_event()
    if handle then
      local ok = handle:start(dir, {}, function(err, name)
        if not err and (not name or names[name:lower()]) then
          vim.schedule(function()
            if not handle:is_closing() then M.later(buf, callback) end
          end)
        end
      end)
      if ok then table.insert(next_set, handle) else stop(handle) end
    end
  end
  for _, old in ipairs(watches[buf] or {}) do stop(old) end
  watches[buf] = next_set
  -- A checkout between the status read and the subscription can have
  -- missed the first notification.
  M.later(buf, callback)
end

return M
