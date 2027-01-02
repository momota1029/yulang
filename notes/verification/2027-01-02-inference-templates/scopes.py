"""Inject matched scopes into a disposable git archive. No extra Cargo features."""
from pathlib import Path
import sys

root = Path(sys.argv[1]).resolve(strict=True)
if any((p / ".git").exists() for p in (root, *root.parents)):
    raise ValueError('use an archive outside a checkout')
src = root / 'crates/yu-core/src'
rows = src / 'effect/nominal/syntax/script/rows'
here = Path(__file__).resolve().parent


def path(name):
    return rows.with_suffix('.rs') if not name else rows / (name + '.rs')


def replace(name, old, new):
    p = path(name)
    s = p.read_text()
    assert s.count(old) == 1, (p, old, s.count(old))
    p.write_text(s.replace(old, new))


def wrap(name, key, start, end=''):
    p = path(name)
    s = p.read_text()
    token = 'fn ' + key
    assert s.count(token) == 1, (p, token)
    at = s.index('{', s.index(token)) + 1
    if end:
        stop = s.index('\n}', at) if key == 'solve_component(' else s.index('\n    }', at)
        s = s[:stop] + '\n' + end + s[stop:]
    p.write_text(s[:at] + '\n' + start + '\n' + s[at:])


scopes = [
    ('', 'solve_with(', 'W'),
    ('source', 'check_root(', 'R'),
    ('source', 'check_expression_once(', 'X'),
    ('source', 'check_function_field(', 'F'),
    ('source', 'solve_component(', 'C'),
    ('source/result_calls', 'preview_uses<', 'U'),
    ('source', 'expr(', 'E'),
    ('defaults', 'solve_from(', 'S'),
]
if __name__ == '__main__':
    (src/'template_clock.rs').write_text((here/'clock.rs').read_text())
    with (src/'lib.rs').open('a') as f:
        f.write('\npub mod template_clock;\n')
    for name, key, tag in scopes:
        wrap(name, key, "let _timer = crate::template_clock::enter(b'" + tag + "');")
