-- Run with FUZUKUE_SYNC_SERVER and, optionally, pdftotext on PATH.
local api, fn = vim.api, vim.fn
local runtime = vim.env.NVPLUGIN or vim.fs.dirname(vim.fs.dirname(vim.fs.abspath(arg[0])))
local old, root = fn.getcwd(), fn.tempname() .. " paper"
vim.opt.runtimepath:prepend(runtime)
local messages, shown, updates = {}, {}, {}
vim.notify = function(text) table.insert(messages, text) end
local function wait(n)
  assert(vim.wait(30000, function() return #updates >= n end, 40), table.concat(messages, "\n"))
end
local function check(path, expected)
  assert(fn.readfile(path, "b", 1)[1]:match("^%%PDF"))
  if fn.executable("pdftotext") == 1 then
    local result = vim.system({ "pdftotext", path, "-" }, { text = true }):wait()
    assert(result.code == 0 and result.stdout:find(expected, 1, true), result.stdout)
  end
end

local function run()
  fn.mkdir(root .. "/parts", "p")
  vim.cmd.cd(root)
  fn.writefile({ [[\documentclass{amsart}]], [[\begin{document}]], "Parent.",
    [[\input{parts/proof}]], [[\end{document}]] }, "main.tex")
  fn.writefile({ "Original." }, "parts/proof.tex")
  fn.writefile({ "Author PDF" }, "main.pdf")
  require("yumark").setup({ root = root, follow = "off", preview_open = function(path)
    table.insert(shown, path)
  end })
  vim.cmd.runtime("plugin/yumark.lua")
  api.nvim_create_autocmd("User", { pattern = "YumarkPreviewUpdated", callback = function(ev)
    table.insert(updates, ev.data)
  end })
  vim.cmd.edit("parts/proof.tex")
  vim.cmd("%s/Original/Draft/")
  vim.cmd.YumarkPreview()
  wait(1)
  assert(#shown == 1 and shown[1] == updates[1].path and updates[1].entry == "main.tex")
  assert(vim.bo.modified and fn.readfile("parts/proof.tex")[1] == "Original.")
  check(shown[1], "Draft")
  check(shown[1], "Parent")
  vim.cmd("%s/Draft/Published/")
  vim.cmd.write()
  wait(2)
  assert(#shown == 1 and updates[2].path == shown[1])
  check(shown[1], "Published")
  vim.cmd.edit("main.tex")
  vim.cmd("%s/Parent/Revised/")
  vim.cmd.write()
  wait(3)
  check(shown[1], "Revised")
  if updates[3].literal_commands ~= nil then
    assert(updates[3].literal_commands == 0)
    api.nvim_buf_set_lines(0, 2, 3, false, { [[Revised. \Legacy{A} and \Legacy{B}.]] })
    api.nvim_exec_autocmds("FileChangedShellPost", { buffer = 0 })
    wait(4)
    assert(updates[4].literal_commands == 2 and updates[4].raw == 0)
    assert(messages[#messages]:find("本文に残った TeX 命令 2 件", 1, true))
    assert(fn.readfile("main.tex")[3] == "Revised.")
  end
  assert(#shown == 1 and fn.readfile("main.pdf")[1] == "Author PDF")
  assert(fn.filereadable("main.yu") + fn.filereadable("main.yu.map.json") == 0)
  vim.cmd.YumarkPreviewStop()
  assert(fn.filereadable(shown[1]) == 0)
  print("Neovim TeX preview: dirty fragment, PDF, refresh on child and parent save, cleanup OK")
end
local ok, err = xpcall(run, debug.traceback)
require("yumark.pdf").stop()
vim.cmd.cd(old)
fn.delete(root, "rf")
assert(ok, err)
