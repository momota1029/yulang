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
  local subscription = root .. "\0" .. table.concat(files, "\0")
  if subscriptions[buf] == subscription then return end
  subscriptions[buf] = subscription
  local dirs, next_set = {}, {}
  for _, path in ipairs(files) do
    local file = vim.fs.joinpath(root, path)
    local dir = vim.fs.dirname(file)
    dirs[dir] = dirs[dir] or {}
    dirs[dir][vim.fs.basename(file):lower()] = true
  end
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
