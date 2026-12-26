"""Chapter 4. Check declarations at use sites, including the negative halves."""
from . import Gap


def cases(book):
    ch = book.chapter('04')
    ch('fail "oops"').run('1\n', before='my cond = true\nmy fail(s:str):never = builtin::abort "%{s}"', after='say x')
    ch("my id(x: 'a)").run('3\nyes\n', after='say: id 3\nsay: id "yes"')
    ch('([] as list int)').roots('[]')
    pair = ch('my (a: int, b: str)')
    line, binding = pair.code.splitlines()
    pair.roots('3', part=line, prefix='(', suffix=') 3')
    pair.run('1\ntwo\n', part=binding, before='my p = (1,"two")', after='say a\nsay b')
    ch('my f(): {x: int}').run('2\n', after='say: g f().x')
    ch("my keep (x:'f 'a)").run('[1]\ntag\n', after='say: keep one.value\nsay two.value.left')
    ch('// spread').roots('{x: 3, y: 4}, {x: 1, y: 2}', before='my base = {x:1,y:2}')
    ch('my base = { x: 1').roots('{x: 3, y: 2}, {x: 1, y: 2}')
    ch('my get_x').roots('1')
    ch('my with_port').run('8080\n9\n', after='say: (with_port {}).port\nsay: (with_port {port:9,}).port')
    ch('tuple struct').add()
    ch('my id = user_id').roots('7, 1')
    ch('our p.norm2').run('25\n', after='my p = point {x:3,y:4}\nsay p.norm2')
    tags = ch('my f(x: :{ready, some int}) = ...')
    for line, name in zip(tags.code.splitlines(), ('f', 'g'), strict=True):
        tags.run('1\n', part=line.split('...')[0], suffix='1', after=f'say: {name} :ready')
    signature = '(:ready | :some int) -> :ready | :some int'
    ch('pub pick (x: :{some').run('3\n', types=(f'pick: {signature}', f'keep: {signature}'))
    ch('pub twice(x: :id int').reject('Duplicate("id")', at='id', occurrence=2)
    empty = ch('pub keep (x: :{})')
    empty.add(part=empty.code.splitlines()[0], types=('keep: :{} -> :{}',))
    empty.reject('InconsistentTypes', at='keep :ready')
    ch('pub convert (x: :{flag').run('(1, 0, 7)\n',
                                    types=('convert: (:flag bool | :num int) -> :num int',))
    ch("enum opt 'a").run('42\n', after='my e = event::moved {x:40,y:2}\ncase e:\n'
                           '    event::moved {x,y} -> say (x+y)\n    _ -> say 0')
    tree = ch("enum tree 'a")
    # The constructor signature between the two declarations is the expected type.
    tree.run('1\n', part=tree.code.split('\n\n')[0], after=tree.code.splitlines()[-1] +
             '\ncase f tree::leaf tree::leaf:\n    tree::node x l r -> say x\n    tree::leaf -> say 0')
    ch('not_found { path: str').add()
    ch('type meters').run('5\n', after='my five:meters = 5\nsay five')
    ch("type list 'a").add(gap=Gap('declaration', 'Unsupported(TypeDeclaration)', "type list 'a"))
    ch('pub r.get()').note = 'prelude の type ref の内部。利用側の参照は §3c.6 で検査。'
    general = ch('my id2')
    general.roots('(1, "text")')
    # An unconstrained result can be int | str. Require distinct outputs.
    general.reject('Branch(Inconsistent)', after='my a:int = id2 1\nmy b:str = id2 "text"')
    ch('my depth(').run('4\n', after='say: depth(42,3)')
    ch('my a = make b').reject('BeforeInitialization("b")', at='b')

    ch = book.chapter('04b')
    ch('my joined').run('[1, 2, 1, 2]\n', after='say joined')
    ch('my a = mat').roots('vec [17, 39], 61, mat [[7, 10], [15, 22]]')
    signature = ch('qr_update :')
    function, expected = signature.code.strip().split(' : ')
    signature.add(part=function, prefix='our update = ', types=('update: ' + expected,))
    ch('my r = [[').roots('[[5.0, 10.0, -5.0]], [[3.0, 6.0, -3.0]]')
