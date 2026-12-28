-- Run with FUZUKUE_SYNC_SERVER set. Uses the real editor and converter.
local api, fn = vim.api, vim.fn
local runtime = vim.env.NVPLUGIN or vim.fs.dirname(vim.fs.dirname(vim.fs.abspath(arg[0])))
local old, root = fn.getcwd(), fn.tempname() .. " 原稿"
vim.opt.runtimepath:prepend(runtime)
local messages, results = {}, {}
vim.notify = function(msg) table.insert(messages, msg) end

local function wait(test)
  assert(vim.wait(30000, test, 40), table.concat(messages, "\n"))
end

local function text(file)
  return table.concat(fn.readfile(file), "\n")
end

local function edit(path, from, to)
  local lines = text(path)
  assert(lines:find(from, 1, true), lines)
  local new = lines:gsub(from, to, 1)
  fn.writefile(vim.split(new, "\n", { plain = true }), path .. ".next")
  assert(fn.rename(path .. ".next", path) == 0)
end

local function feed(key)
  api.nvim_feedkeys(key, "xt", false)
end

local function run()
  fn.mkdir(root .. "/parts", "p")
  vim.cmd.cd(root)
  local tex, draft, section = "my paper.tex", "my paper.yu", "parts/proof.tex"
  fn.writefile({
    [[% author's note]], [[\documentclass{amsart}]], [[\begin{document}]],
    [[\section{Introduction}]], [[This is a short paragraph.]], [[\input{parts/proof}]],
    [[\end{document}]],
  }, tex)
  fn.writefile({ [[% untouched]], [[Here is the proof.]] }, section)
  local sync = require("yumark")
  sync.setup({ root = root, follow = "off" })
  vim.cmd.runtime("plugin/yumark.lua")
  api.nvim_create_autocmd("User", { pattern = "YumarkSynced", callback = function(ev)
    table.insert(results, ev.data)
  end })
  vim.cmd.edit(fn.fnameescape(tex))
  vim.cmd.YumarkSync()
  wait(function() return #results == 1 end)
  assert(vim.fs.basename(api.nvim_buf_get_name(0)) == draft)
  local manuscript = api.nvim_get_current_buf()
  local function jump_to(name)
    vim.cmd.YumarkJump()
    wait(function() return vim.fs.basename(api.nvim_buf_get_name(0)) == name end)
    assert(vim.fn.expand("<cword>") == "proof")
    assert(not vim.bo.modified)
  end
  assert(fn.search([[Here is the \zsproof]], "w") > 0)
  jump_to("proof.tex")
  jump_to(draft)
  assert(api.nvim_get_current_buf() == manuscript and #results == 1)
  local section_buf = fn.bufnr(section)
  local prior = api.nvim_buf_get_lines(section_buf, 0, -1, false)
  local function changed_target(modified, reason)
    api.nvim_buf_set_lines(section_buf, 0, -1, false, { "another revision" })
    vim.bo[section_buf].modified = modified
    local before = #messages
    vim.cmd.YumarkJump()
    wait(function() return #messages > before end)
    assert(messages[#messages]:find(reason) and api.nvim_get_current_buf() == manuscript)
    api.nvim_buf_set_lines(section_buf, 0, -1, false, prior)
    vim.bo[section_buf].modified = false
  end
  changed_target(true, "保存")
  changed_target(false, "再読み込み")
  local function lines() return table.concat(api.nvim_buf_get_lines(manuscript, 0, -1, false), "\n") end
  vim.cmd("%s/short/clear/")
  vim.cmd.write()
  vim.cmd.YumarkSyncPreview()
  wait(function() return vim.wo.diff end)
  assert(text(tex):match("short") and vim.bo.buftype == "nofile")
  feed("q")
  assert(text(tex):match("short") and #api.nvim_list_tabpages() == 1)
  vim.cmd.YumarkSyncPreview()
  wait(function() return vim.wo.diff end)
  feed("\r")
  wait(function() return #results == 2 end)
  assert(text(tex):match("clear") and text(tex):match("author's note"))
  assert(fn.isdirectory(results[2].backup) == 1)
  sync.setup({ root = root, on_save = true })
  -- Detect an external change made before the watcher starts, followed by
  -- two atomic replacements while the parent remains open.
  edit(section, "Here", "There")
  wait(function() return #results == 3 end)
  assert(results[3].mode == "follow" and lines():match("There"))
  edit(section, "There", "Here")
  edit(section, "proof", "argument")
  wait(function() return #results == 4 end)
  assert(lines():match("Here is the argument"))
  vim.cmd("%s/argument/observation/")
  vim.cmd.write()
  wait(function() return #results == 5 end)
  assert(text(section) == "% untouched\nHere is the observation.")
  vim.cmd("%s/clear/small/")
  edit(tex, "clear", "large")
  wait(function() return table.concat(messages):find("未保存") end)
  assert(vim.bo.modified and lines():find("small") and text(draft):find("clear"))
  sync.setup({ root = root, follow = "off" })
  vim.cmd.write()
  local answer
  vim.ui.select = function(items, opts, callback)
    assert(opts.format_item("tex"):find("large") and opts.format_item("yumark"):find("small"))
    assert(items[1] == "tex" and items[2] == "yumark")
    callback(answer)
    answer = "yumark"
  end
  vim.cmd.YumarkSync()
  wait(function() return answer ~= nil end)
  assert(text(tex):find("large") and text(draft):find("small"))
  vim.cmd.YumarkSync()
  wait(function() return #results == 6 end)
  assert(text(tex):find("small") and text(draft):find("small"))
  -- A collaborator sent the paper first and checked in the generated
  -- source and its two enclosing directories in separate operations.
  sync.setup({ root = root })
  edit(tex, "This is a small paragraph.", "This is a small paragraph.\n\\input{generated/data/table}")
  wait(function() return #results == 7 end)
  assert(results[7].mode == "follow")
  fn.mkdir("generated")
  vim.wait(1250)
  fn.mkdir("generated/data")
  vim.wait(1250)
  fn.writefile({ "The generated data arrived." }, "generated/data/table.tex")
  wait(function() return #results == 8 end)
  assert(results[8].mode == "follow" and lines():find("generated data arrived"))
  assert(text(tex):find([[\input{generated/data/table}]], 1, true))
  print("Neovim: creation, diff cancel/apply, external changes, on-save, unsaved buffer, conflict cancel/choice OK")
end

local ok, err = xpcall(run, debug.traceback)
require("yumark.watch").clear()
vim.cmd.cd(old)
vim.fn.delete(root, "rf")
assert(ok, err)
