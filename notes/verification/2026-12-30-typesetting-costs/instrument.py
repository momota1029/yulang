"""Add disjoint timers to a temporary source copy for release diagnostics."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "crates/yu-core/src"
base = root/"effect/nominal/syntax"
prefix = """
        let mut mark_beg = std::time::Instant::now();
        let mut mark_end = |label: &str| {
            let now = std::time::Instant::now();
            eprintln!("stage_ns {} {}",label, now.duration_since(mark_beg).as_nanos());
            mark_beg = std::time::Instant::now();
        };
"""


def trace(filename, start, times):
    code = filename.read_text()
    i = code.index(start)
    code = code[:i] + prefix + code[i:]
    for key, next_step in times:
        i = code.index(next_step, i+len(prefix) if next_step == start else i)
        entry = f'mark_end("{key}");\n        '
        code = code[:i] + entry + code[i:]
        i += len(entry) + len(next_step)
    filename.write_text(code)


trace(root/"bin/yuami.rs", "let mut start_lock = false", [
    ("options", "let native_file = host"),
    ("prelude", "let result = input.warn"),
    ("compiled", "let mut out = io::stdout().lock()"),
    ("fonts", "let (roots, boxes) = script.run_with_print_inputs"),
    ("execute", '#[cfg(feature = "pdf")]\n            if !documents.is_empty()'),
    ("pdf", "Ok(roots)"),
    ("cleanup", "realm::after_run(plan, start_lock)?;"),
])
trace(base/"script/demand.rs", "let surface = lib\n", [
    ("parse", "let link = lib"),
    ("link", "let mut renderer;"),
    ("literals", "let compile = |items:"),
    ("body", "if let Some(warn) = warn"),
])
trace(base/"script.rs", "let (revision, document, items, editor) = match reuse", [
    ("load", "let mut preamble = super::modules::Preamble::default()"),
    ("headers", "d.effects.catalog.link_errors()?"),
    ("roles", "let (mut headers, has_initializers) = d.linked_headers("),
    ("declarations", "let mut inspection = rows::Store::inspection(&statements)"),
    ("statements", "public.extend(aliases.map("),
    ("group", "// Calls check the open body before specialization."),
    ("methods", "d.resolve_layouts()?"),
    ("layouts", "let links = crate::recursive::branch::Links"),
    ("assembly", "let code = match assembled"),
    ("code", "let mut script = Script::new(code, d.steps, d.publish)"),
])
