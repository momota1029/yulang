"""Chapter 5 and the effect examples in traps.md."""
ASK = 'act ask:\n    our get: () -> int'
LOG = 'act log:\n    our write: str -> ()'
IO = 'act io:\n    our write: str -> ()'


def cases(book):
    from . import Gap
    ch = book.chapter('05')
    coin = ch('my bit')
    coin.reject('Unhandled("flip::coin")')
    ch('act ref_update').add(gap=Gap('effect', 'Unsupported(WhereClause)', "where 'b: Display"))
    ch('our all_paths').run('[true, false]\n', before=coin.code.split('my bit')[0],
                             after='say: all_paths (flip::coin())')
    ch('ask::choose true').roots('1, 2', before='act ask:\n    our choose: bool -> int',
        prefix='my ask_one(action:[ask] int) = ',
        after='catch (ask_one (ask::choose true)): ask::choose x, k -> k 2\n'
              'catch (ask_one (ask::choose false)): ask::choose x, k -> k 2')
    ch('our run_console').run('42\n', before='act console:\n    our read: () -> str\n'
                               '    our println: str -> ()',
                               after='say: run_console (console::read())')
    ch("pub act sub 'a").roots('0')
    ch('our compose').add()
    allowed = ch('my invalid')
    allowed.run('1\n', part=allowed.code.rsplit('my invalid', 1)[0], before=ASK,
                after='say: exposed (\\() -> ask::get())')
    allowed.reject('InvalidHandler', before=ASK+'\n'+LOG)
    ch('act local =').run('local\n', after='say local::label', gap=Gap(
        'effect', 'Unsupported(ActDeclaration)', 'act local = original with:\n    our label = "local"'))
    ch('my helper = 10').run('20\n', after='say copy::twice',
                                gap=Gap('effect', 'Unsupported(BindingHeader)', 'my helper ='))
    ch('my helper ()').roots('42', after='catch copy::twice(): copy::tick(), _ -> 42',
                              gap=Gap('effect', 'Unsupported(BindingHeader)', 'my helper () ='))
    ch('error path_err').add(before='type path = str')
    ch('(each [1, 2, 3])').roots('[1, 2, 3]')
    ch('    1\nelse:').roots('1')
    ch('1 else: 0').roots('1')

    ch = book.chapter('traps')
    t2 = ch('my f(g:')
    t2.add(part=t2.code.split('...')[0], suffix='()', before='act undet:\n    our coin: () -> bool')
    handler = ch('catch a:\n    io')
    arm = handler.code[handler.code.index('catch a:'):].split('...')[0]
    handler.add(before=IO, part=arm, prefix='my f(a:[io] _) = ', suffix='k()')
    console = IO + '\nact console:\n    our print: str -> ()'
    handler.reject('InvalidHandler', before=console, part=arm,
                   prefix='my f(a:[console] _) = ', suffix='k()')
    t2b = ch('my f(a: [console]')
    first, _, last = t2b.code.split('...')
    t2b.add(part=first, suffix='k()', before=console)
    bad_arm = t2b.code.splitlines()[-1].split('...')[0]
    t2b.reject('InvalidHandler', before=console, prefix=first+'k()\n', part=bad_arm, suffix='k()')
    ch('my f(g): [io]').add(before=IO)
    ch('// g に _').note = 'T3 の二つの拒否条件を列挙したコメント。'
