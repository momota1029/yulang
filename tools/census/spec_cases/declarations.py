"""§§1–2. Check each scope against its own declarations and isolated files."""
from pathlib import Path
from . import Gap


def theme(*versions):
    files = {}
    for version in versions:
        files[f"{version}/realm.toml"] = f'[realm]\nname = "theme"\nversion = "{version}"\n'
        files[f"{version}/colors.yu"] = f'pub palette = "{version}"\n'
    return dict(files=files, install=versions)


def cases(book):
    ch = book.chapter('01')
    ch('block doc。').run('ok\n', after='say "ok"')
    ch('my g x = x').run('4\n', after='say: h (g (f 3))')
    ch('if cond:').roots('1, 1', before='my cond = true\nmy a = 1\nmy b = 2')
    layout = ch('f x y（y')
    continued, separate, method = layout.code.split('\n\n')
    layout.roots('3', before='my f x y = x+y\nmy x = 1\nmy y = 2', part=continued)
    layout.roots('1, 2', before='my f x = x\nmy x = 1\nmy y = 2', part=separate)
    layout.roots('[2, 3]', before='my xs = [1,2]\nmy f x = x+1', part=method)
    ch('colon application').roots('4, 4, 4', before='my f x = x+1\nmy x = 3')
    ch('f xs.map').roots('3, 3', before='my f x = x\nmy xs = {map:3,}')
    ch('pub prefix(not)').note = '標準の演算子表を定義する側の抜粋。通常のファイルでは既に宣言済み。'
    checks = Path(__file__).resolve().parents[3] / 'examples/infix/checks.yu'
    ch('infix (returns)').add(files={'checks.yu': checks.read_text(encoding='utf-8')},
                             after='use mod checks::raises\nerror key_err:\n    missing str\n'
                                   'mod test:\n    my yes = (1 + 1) returns 2', tests=1)
    # Operator declarations must remain in the header. §2.1 permits later literals.
    ch('nullfix (if)').run('3\n', after='my n = 2\nmy if? = 3\nsay x')

    ch = book.chapter('02')
    ch('pub exported').run('42\n', after='say exported')
    add = ch('my add x y')
    for line in add.code.splitlines()[::2]:
        add.run('5\n', part=line, after='say: add 2 3')
    ch('my fact n').run('(120, 2)\n', after='say (fact 5, a)')
    order = ch('my even n')
    order.run('(true, 3)\n', part=order.code.split('\nmy c =')[0], after='say (even 4, a)')
    order.reject('BeforeInitialization("d")', at='d')
    compute = 'my compute n = n'
    higher = ch('my k = map h')
    helpers = compute + '\nmy map f xs = std::data::list::map xs f'
    higher.reject('BeforeInitialization("late")', before=helpers)
    higher.run('[4, 5]\n', before=helpers + '\n' + higher.code.splitlines()[0],
               part=higher.code.split('\n', 2)[2], after='say: k2 [1, 2]')
    ch('my fs = [h]').reject('BeforeInitialization("late")', before=compute, at='late')
    forward = ch('g 2 ')
    forward.roots('3', part=forward.code.split('\n\n')[0], before=compute)
    forward.reject('BeforeInitialization("late")', before=compute, at='late')
    ch('my base = 10').run('12\n', after='say: f 2')
    ch('our x.tap').run('25\n25\n', after='my p = {x:3, y:4}\nsay: p.norm2.tap (\\v -> say v)',
                        gap=Gap('declaration', 'Unsupported(PatternFieldTail)', '.tap'))
    ch('struct point:').run('25\n', after='my p = point {x:3,y:4}\nsay p.norm2',
                             gap=Gap('resolution', 'Unknown("with")', 'with'))
    visibility = ch('// shapes.yu')
    shapes, main = visibility.code.split('// main.yu\n')
    files = {'shapes.yu': shapes.removeprefix('// shapes.yu\n').strip() + '\n'}
    visible, _ = main.split('my c =', 1)
    visibility.run('3\n', part=visible.rstrip(), files=files, after='say p.x')
    visibility.reject('Unknown("cache")', part=main.rstrip(), files=files,
                      at='::cache', occurrence=1)
    companion = ch('// realm の shapes.yu')
    shapes, main = companion.code.split('// 別の band の main.yu\n')
    files = {'shapes.yu': shapes.rstrip() + '\n'}
    public, _ = main.split('p.square 3', 1)
    companion.roots('25', part=public.rstrip(), files=files)
    companion.reject('InconsistentTypes', part=main.rstrip(), files=files,
                     at='p.square 3', occurrence=1)
    ch('mod geometry').roots('(0, 0)')
    helper = ch('mod helper;')
    for declaration in helper.code.splitlines():
        helper.run('42\n', part=declaration, files={'helper.yu':'pub x = 42\n'}, after='say helper::x')
    ch('mod test named').add(tests=2)
    ch('my secret').run('1\n', after='say inner::get')
    uses = ch('use noisy')
    imports = ('mod my_module:\n    pub old_name = 1\n'
               'mod noisy:\n    pub debug = 0\n    pub two = 2')
    uses.run('3\n', before=imports, after='say: new_name + two',
             gap=Gap('resolution', 'Unknown("std")', 'use std::core::ops::{(+), (-)}'))
    uses.run('3\n', before=imports, part=uses.code.split('\n', 2)[-1], after='say: new_name + two')
    uses.reject('Unknown("debug")', before=imports, part=uses.code.splitlines()[-1], after='say debug')
    ch('our use std::data::list').run('[2]\n', after=r'say: map [1] (\x -> x+1)')
    conflicts = ch('my map f xs')
    glob, named = conflicts.code.split('\n\n')
    conflicts.run('7\n', part=glob.split('...')[0], after='    7\nsay: map 0 []')
    conflicts.reject('Duplicate("map")', part=named.split('...')[0], after='    7')
    ch('opt::just 1').roots('opt::just 1, ()', stdout='hi')
    ch('mod point:').run('0\n', after='say point::origin.x')
    setup = theme('1.0.0')
    setup['files']['helper.yu'] = 'pub answer = 42\n'
    ch('use realm/helper').run('42\n1.0.0\n7\n', before='mod inner:\n    pub value = 7',
                                after='say answer\nsay palette\nsay value', **setup)
    ch('as old_palette').run('1.9.0\n1.10.0\n', after='say old_palette\nsay new_palette',
                             **theme('1.9.0', '1.10.0'))
    # The example names illustrative public origins. Check resolution on an empty machine.
    ch('use github.com/').reject(
        "no matching remote release for github.com/team/theme v1.9. "
        "Use 'yuami fetch FILE' with network access to install dependencies",
        at='use github.com/team/theme/colors::palette as a v1.9')
