# Yumark for Neovim

Edit LaTeX and Yumark in the same project with Neovim 0.11 or newer.
Install [Fuzukue v3 preview.14](https://github.com/momota1029/fuzukue/releases/tag/v3.0.0-preview.14)
or a newer preview on the machine running Neovim. The plugin invokes the
bundled `fuzukue-v3-server` locally. Keep its companion binaries and fonts
in place. No running desktop, cloud account, or TeX installation is needed
for synchronization.

## Install

Download [yulang-yumark-neovim.zip](https://github.com/momota1029/yuami/releases/download/v0.2.0-preview.24/yulang-yumark-neovim.zip).
In Neovim, `:echo stdpath('data')` prints the data directory. Unzip into
`site/pack/yulang/start` under that directory. The resulting path should
end in `start/yumark.nvim/plugin/yumark.lua`. Restart Neovim and run
`:help yumark`. Alternatively, put this `apps/neovim` directory on
`runtimepath` before the plugin loading phase.

The default installation locations are detected automatically. For a custom
location set `FUZUKUE_SYNC_SERVER` to the absolute executable path in your
shell or use `server` in your configuration. Under WSL use the Linux helper.

## Preview a TeX manuscript

Open a saved `.tex` file and run `:YumarkPreview`. It uses the in-memory
text of modified files, including the parent, sections, local styles and
bibliographies. If only one parent includes the section, it previews the
whole document. It opens a temporary PDF and refreshes that file when you
save a dependency. Some PDF viewers need a manual reload. To stop updates
and remove the temporary file, run `:YumarkPreviewStop`.

Preview creates no project files. The Yumark typesetter interprets supported
LaTeX and does not invoke TeX or a shell. It may lay out the paper differently
from the publisher's TeX engine. Check conversion warnings and the final PDF.

## Synchronize two editable manuscripts

1. Open the parent `.tex` file and save any changes.
2. Run `:YumarkSyncPreview`. Review the change in a temporary diff. Press
   `<CR>` to apply the entire plan or `q` to cancel. `:YumarkSync` skips
   the review and prompts only for overlapping changes.
3. Edit either manuscript. Keep the adjacent `.yu.map.json`, the generated
   attachments and any `.yu.tex.snapshot` alongside the `.yu` file.
   Run `:YumarkSync` to send your edits to the other representation.

When a coauthor changes a tracked TeX file, for example after a Git pull,
the default watcher imports the new content and keeps local Yumark edits
pending. It does not commit, fetch or push. Unsaved buffers and conflicting
edits stop automatic application. If two edits overlap, choose the side to
keep for each passage. A stale choice never gets applied to a later version.
Changing the same paragraph on two sides may still require a manual merge.
An unsupported structural rewrite stops before changing either manuscript.
Originals are backed up in `Fuzukue-backups` before replacement.

With Fuzukue v3 preview.22 or later, missing inputs such as
`generated/results.inc` are tracked even when the folder has not arrived yet.
For a chapter shared between editions, put a comment such as
`% !TeX root = ../en/paper.tex` at the top. Its path is relative to that
chapter. The chosen master must be in the same workspace and include the chapter.

## Jump to the paired source

With Fuzukue v3 preview.26 or a build that supports `--tex-sync --positions`, place the cursor
on a word or math command and run `:YumarkJump`. The command opens the other
source at the corresponding character or command. In a combined manuscript
it can take you back to the included chapter. Save and sync both sides
first. No PDF is built, and the jump does not modify either file.

## Optional configuration

```lua
require("yumark").setup({
  follow = "update",  -- "notify" or "off" also work
  on_save = false,    -- true syncs an established pair in both directions
  open_on_create = true,
  -- preview_open = function(path) vim.ui.open(path) end,
  -- root = "/absolute/path/to/project",
  -- server = "/absolute/path/to/fuzukue-v3-server",
})
vim.keymap.set("n", "<leader>yp", "<Plug>(YumarkPreview)")
vim.keymap.set("n", "<leader>ys", "<Plug>(YumarkSync)")
vim.keymap.set("n", "<leader>yd", "<Plug>(YumarkSyncPreview)")
vim.keymap.set("n", "<leader>yj", "<Plug>(YumarkJump)")
```

For a clickable status line, add this to an existing status line configuration.

```lua
vim.opt.statusline:append(" %@v:lua.require'yumark'.click@ 同期 %T")
```

The optional `yuami-lsp` provides diagnostics and completion for `.yu` files.
Install it on your PATH and use `vim.lsp.enable("yuami")`. With the preview.23
plugin archive, use `vim.lsp.enable("yulang")` and the compatible `yulang-lsp` command.
The plugin handles synchronization with or without the language server.
