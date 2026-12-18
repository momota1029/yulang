"""Exercise the stdio server in a disposable Neovim 0.11+ editing session."""
from pathlib import Path
import shutil
import sys
import tempfile

import pynvim


def check(editor, binary, folder):
    lua = editor.exec_lua

    def wait(label, condition, *args):
        if not lua(
            "local arg = {...}; return vim.wait(10000, function() "
            + condition + " end, 20)", *args
        ):
            raise AssertionError((
                label, editor.current.window.cursor, editor.current.line,
                lua("return vim.diagnostic.get(0)"), editor.command_output("messages"),
            ))

    def edit(path):
        lua("vim.cmd.edit(vim.fn.fnameescape(...))", str(path))
        editor.current.buffer.options["filetype"] = "bib" if path.suffix == ".bib" else "yulang"
        client = lua("""
            local server, root = ...
            return vim.lsp.start({
                name = 'yulang-lsp', cmd = {server}, root_dir = root,
                flags = {debounce_text_changes = 30},
            })
        """, str(binary), str(folder))
        wait("initialize", """
            local c = vim.lsp.get_client_by_id(arg[1])
            return c and c.initialized and vim.lsp.buf_is_attached(0, c.id)
        """, client)
        return client

    prefix = 'say "和文 🦋"; '
    col = len(prefix.encode())
    source = 'my inc(n: int) = n + 1\r\n' + prefix + 'inc 2\r\n'
    file = folder / "試作 🦋.yu"
    file.write_bytes(source.encode())
    client = edit(file)
    wait("semantic tokens", """
        local ts = vim.lsp.semantic_tokens.get_at_pos(0, 1, arg[1]) or {}
        return ts[1] and ts[1].type == "function" and ts[1].start_col == arg[1]
    """, col)
    assert editor.current.buffer.options["fileformat"] == "dos"
    assert not lua("return vim.diagnostic.get(0)")
    editor.current.window.cursor = (2, col + 1)
    lua("vim.lsp.buf.hover()")
    wait("hover", """
        for _,win in ipairs(vim.api.nvim_list_wins()) do
            if vim.api.nvim_win_get_config(win).relative ~= '' then
                local buf = vim.api.nvim_win_get_buf(win)
                local lines = vim.api.nvim_buf_get_lines(buf, 0, -1, false)
                if table.concat(lines, " "):find("inc: int", 1, true) then return true end
            end
        end
    """)
    lua("vim.lsp.buf.definition()")
    wait("local definition", "return vim.deep_equal(vim.api.nvim_win_get_cursor(0), {1, 3})")
    editor.input("G$ciwtrue<Esc>")
    wait("bad argument", """
        local d = vim.diagnostic.get(0)
        return d[1] and d[1].lnum == 1 and d[1].severity == vim.diagnostic.severity.ERROR
    """)
    editor.input("u")
    wait("undo", """
        return vim.api.nvim_get_current_line() == arg[1] and #vim.diagnostic.get(0) == 0
    """, prefix + "inc 2")

    editor.input("G$A; ]<CR>my ok = 3<CR>)<Esc>")
    wait("two unexpected closers", """
        local issues = vim.diagnostic.get(0)
        if #issues ~= 2 then return false end
        table.sort(issues,function(a,b) return a.lnum < b.lnum end)
        return issues[1].lnum == 1 and issues[1].col == arg[1]
            and issues[2].lnum == 3 and issues[2].col == 0
    """, col + len("inc 2; "))
    editor.input("u")
    wait("undo both syntax errors", """
        return vim.api.nvim_buf_line_count(0) == 2 and #vim.diagnostic.get(0) == 0
    """)

    editor.options["completeopt"] = "menuone,noselect"
    lua("vim.lsp.completion.enable(true, ..., 0)", client)
    editor.current.window.cursor = (2, col)
    editor.input("Cin")
    wait("insert", "return vim.fn.mode() == 'i' and vim.api.nvim_get_current_line():sub(-2) == 'in'")
    lua("vim.lsp.completion.get()")
    wait("completion", """
        local items = vim.fn.complete_info().items
        return items[1] and items[1].word == 'inc' and vim.fn.pumvisible() == 1
    """)
    editor.input("<C-n><C-y> 2<Esc>")
    wait("accept", """
        return vim.fn.mode() == 'n' and vim.api.nvim_get_current_line() == arg[1]
            and #vim.diagnostic.get(0) == 0
    """, prefix + "inc 2")
    editor.command("write")
    assert file.read_bytes() == source.encode()

    # Keep the parent loaded without editing it. The first save of an
    # embedded chapter must clear its missing-file diagnostic in place.
    editor.options["hidden"] = True
    paper = Path("examples/yumark_packages")
    shutil.copyfile(paper / "main.yu", folder / "main.yu")
    assert edit(folder / "main.yu") == client
    parent = editor.current.buffer.number
    tick = lua("return vim.api.nvim_buf_get_changedtick(0)")
    wait("missing chapter", """
        local d = vim.diagnostic.get(0)
        return d[1] and d[1].message:find("Missing", 1, true)
    """)
    assert edit(folder / "method.yu") == client
    editor.current.buffer[:] = (paper / "method.yu").read_text().splitlines()
    editor.command("write")
    wait("chapter saved", "return #vim.diagnostic.get(arg[1]) == 0", parent)
    lua("vim.cmd.buffer(...)", parent)
    assert lua("return vim.api.nvim_buf_get_changedtick(0)") == tick
    assert editor.funcs.search("walk;") > 0
    lua("vim.lsp.buf.definition()")
    wait("saved chapter definition", """
        return vim.fn.expand('%:t') == 'method.yu' and vim.fn.expand('<cword>') == 'walk'
    """)
    lua("vim.cmd.buffer(...)", parent)
    editor.current.window.cursor = (1, 0)
    lua("vim.lsp.completion.enable(true, ..., 0)", client)
    assert editor.funcs.search("title:") > 0
    heading = editor.current.line
    editor.input("ciwtitl")
    wait("partial command", """
        return vim.fn.mode() == 'i' and vim.api.nvim_get_current_line() == arg[1]
    """, heading.replace("title:", "titl:"))
    lua("vim.lsp.completion.get()")
    wait("imported command", """
        local items = vim.fn.complete_info().items
        return #items == 1 and items[1].word == 'title' and vim.fn.pumvisible() == 1
    """)
    editor.input("<C-n><C-y><Esc>")
    wait("restored title", """
        return vim.fn.mode() == 'n' and vim.api.nvim_get_current_line() == arg[1]
            and #vim.diagnostic.get(0) == 0
    """, heading)
    assert editor.funcs.search("walk;") > 0
    original = editor.current.line
    editor.input("ciww")
    wait("partial reference", """
        return vim.fn.mode() == 'i' and vim.api.nvim_get_current_line() == arg[1]
    """, original.replace("walk;", "w;"))
    lua("vim.lsp.completion.get()")
    wait("chapter completion", """
        local items = vim.fn.complete_info().items
        return #items == 1 and items[1].word == 'walk' and vim.fn.pumvisible() == 1
    """)
    editor.input("<C-n><C-y><Esc>")
    wait("restored reference", """
        return vim.fn.mode() == 'n' and vim.api.nvim_get_current_line() == arg[1]
            and #vim.diagnostic.get(0) == 0
    """, original)
    lua("vim.lsp.buf.definition()")
    wait("chapter definition", """
        return vim.fn.expand('%:t') == 'method.yu' and vim.fn.expand('<cword>') == 'walk'
    """)
    sample = Path("examples/yumark_sources")
    article = folder / "article.yu"
    bib = folder / "refs.bib"
    shutil.copyfile(sample / "main.yu", article)
    shutil.copyfile(sample / "refs.bib", bib)
    assert edit(article) == client
    article_id = editor.current.buffer.number
    assert edit(bib) == client
    assert editor.funcs.search("check") == 3
    editor.input("ciwchecknew<Esc>")
    wait("unsaved bibliography", """
        local ts = vim.lsp.semantic_tokens.get_at_pos(0, 2, 7) or {}
        return ts[1] and ts[1].type == "label" and ts[1].end_col == 14
            and vim.bo.modified and #vim.diagnostic.get(0) == 0
    """)
    lua("vim.cmd.buffer(...)", article_id)
    lua("vim.lsp.completion.enable(true, ..., 0)", client)
    citation_line = editor.funcs.search("check")
    assert citation_line > 0
    original = editor.current.line
    editor.input("ciwche")
    wait("citation prefix", """
        return vim.fn.mode() == 'i' and vim.api.nvim_get_current_line() == arg[1]
    """, original.replace("check", "che"))
    lua("vim.lsp.completion.get()")
    wait("bibliography completion", """
        local items = vim.fn.complete_info().items
        return #items == 1 and items[1].word == 'checknew' and vim.fn.pumvisible() == 1
    """)
    editor.input("<C-n><C-y><Esc>")
    wait("accept citation", """
        return vim.fn.mode() == 'n' and vim.api.nvim_get_current_line() == arg[1]
            and #vim.diagnostic.get(0) == 0
    """, original.replace("check", "checknew"))
    lua("vim.lsp.buf.references({includeDeclaration=true})")
    wait("references list", "return #vim.fn.getqflist() == 2 and vim.bo.buftype == 'quickfix'")
    results = editor.funcs.getqflist()
    hit, = [i for i in results if i["bufnr"] == article_id]
    assert (hit["lnum"], hit["col"]) == (citation_line, original.encode().index(b"check") + 1)
    entry, = [n for n, i in enumerate(results, 1) if i["bufnr"] != article_id]
    editor.command(f"cc {entry}")
    wait("unsaved citation target", """
        return vim.fn.expand('%:t') == 'refs.bib' and vim.fn.expand('<cword>') == 'checknew'
            and vim.deep_equal(vim.api.nvim_win_get_cursor(0), {3, 6}) and vim.bo.modified
    """)
    assert bib.read_bytes() == (sample / "refs.bib").read_bytes()
    assert article.read_bytes() == (sample / "main.yu").read_bytes()
    lua("vim.lsp.stop_client(...)", client)
    wait("shutdown", "return vim.lsp.get_client_by_id(arg[1]) == nil", client)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        nvim = pynvim.attach("child", argv=[
            "nvim", "--headless", "--embed", "--noplugin", "-u", "NONE", "-i", "NONE", "-n",
        ])
        try:
            check(nvim, Path(sys.argv[1]).resolve(strict=True), Path(tmp))
        finally:
            nvim.close()
    print("Neovim edits, undo, completion menu, hover, highlighting, chapter and citation jumps OK")
