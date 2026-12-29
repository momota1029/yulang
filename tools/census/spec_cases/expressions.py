"""Chapter 3. Observe roots for value examples and check effects on the normal run path."""
MAP = 'my map f xs = xs.map f'


def cases(book):
    ch = book.chapter('03')
    ch('1            // integer').roots('1, 1.5, "hello", true, (), (1, "x"), [1, 2, 3], {x: 1, y: 2}')
    record = ch('空の record')
    fields, blocks = record.code.splitlines(keepends=True)[:4], record.code.splitlines(keepends=True)[4:]
    record.roots('{x: 1, y: 2}, {x: 1}, {x: 1, y: 2}, {x: 1}',
                 part=''.join(fields), before='my x = 1\nmy y = 2')
    record.roots('2', part=blocks[0], before='my x n = n+1')
    record.roots('1, {}, ()', part=''.join(blocks[1:]), before='my x = 1')
    ch('line1').run('line1\n  line2\n' * 2, after='say a\nsay b')
    ch('hex =').roots('"hello Ada", "hex = ff", "     abc", "*******R", "+0x000ff"',
                      before='my name = "Ada"\nmy text = "abcdef"\nmy side = "R"')
    ch('std::data::list::map').add(before='my x = 1\nmy p = {x:2,}\nmy xs = [3]')
    args = ch('x.method y')
    args.roots('3, 3, 3', before='my f x y = x.method y\nmy x = {method:\\v -> v+1,}\nmy y = 2',
               part=args.code.split('f: body')[0])
    args.roots('42', before='my body = 21\nmy f n = n*2', part=args.code.splitlines()[-1])
    ch('my hello ()').add()
    ch('my f {x = 0}').roots('2, 3, 3')
    ch('not x.field').roots('3, false', before='my f r = r.n\nmy x = {n:2,field:true}')
    for anchor, calls in [(r'\x y ->', [('1', '2'), ('1 2', '3')]),
                          (r'\{x, y}', [('(1,2)', '3'), ('{x:1,y:2}', '3'), ('9', '0')])]:
        lambdas = ch(anchor)
        for line, (arg, result) in zip(lambdas.code.splitlines(), calls, strict=True):
            lambdas.roots(result, part=line, prefix='my f = ', after=f'f {arg}')
    block = ch('target with:')
    block.roots('2', part=block.code.split('\n\n')[0])
    block.note = '後半は with の構文図。直後の二例が具体形。'
    ch('my area r = pi').run('true\n', after='say: (area 1 == 3.14159)')
    ch('my area r = c').run('12\n', after='say: area 2')
    ch('elsif n').roots('"zero", 1', before='my n = 0\nmy cond = true\nmy a = 1\nmy b = 2')
    ch('do_something').run('hi\njust 3\n', before='my cond = true\nmy do_something() = say "hi"\nmy x = 3',
                           after='say r')
    ch('x if x < 0').roots('"negative"', before='my n = -2')
    ch('my y = x * 2').roots('7', before='my n = 3')
    ch('my handle = case:').roots('"ok"', before='error http_err:\n    missing str\nmy route x = x\n'
                                  'my req = "ok"\nmy fail_page e = "bad"')
    ch('effect_pat, k').note = 'catch の腕を示す骨格。具体的な要求と継続は第5章で検査。'
    ch('"data" | parse').roots('"data!", [2, 3]', before=MAP + '\nmy f x = x+1\nmy xs = [1,2]\n'
                                'my parse x = x\nmy render x = x+"!"')
    pipe = ch('map f == ys')
    pipe.reject('InconsistentTypes', part=pipe.code.splitlines()[0],
                before='my xs = [1]\nmy map f = f\nmy f = 1\nmy ys = 1')
    pipe.roots('3, false', part=pipe.code.split('\n', 1)[1],
               before='my f x = x\nmy a = true\nmy b = false')
    ch('my request').run('item\nno match\n', after='say: request "GET item"\nsay: request "POST"')
    patterns(book.chapter('03b'))
    control(book.chapter('03c'))


def patterns(ch):
    ch('case point:').roots('"on x axis"', before='my point = (2,0)')
    color = ch('enum color')
    color.roots('"r"', before=color.code.splitlines()[0] + '\nmy c = color::blue',
                part=color.code[color.code.index('case c:'):], warning='unreachable')
    ch('host: h').roots('"localhost:80"', before='my config = {}')
    ch('my read_port').run('80\n42\n', after='say: read_port {}\nsay: read_port {port:42,}')
    ch('my outer').roots('3')
    ch('x if x >= 0').reject('NonExhaustiveCase', before=r'my infix (>=) like (>) = \x -> \y -> not (x < y)' + '\nmy n = 3')
    ch(':flag true').roots('1', before='my x = :flag true')
    ch(':ready ->').run('1\n2\n', after='say: f :ready\nsay: f :waiting')
    destruct = ch('my [first')
    decls, list_pattern = destruct.code.rsplit('my [', 1)
    destruct.run('(1, 2, 3, 4)\n', part=decls, before='my some_point = {x:3,y:4}',
                 after='say (a,b,x,y)')
    destruct.reject('RefutableParameter', part='my [' + list_pattern, before='my some_list = [1,2]',
                    at='[first, ..rest]')
    just = ch('my (just x)')
    just.run('(1, 2)\n', part=just.code.splitlines()[0], after='say (a,b)')
    just.reject('RefutableParameter', part=just.code.splitlines()[1], before='my some_opt = opt::just 1',
                at='just x')
    ch('if x == 2').roots('0')
    alternatives = ch('x | y ->')
    bad, good = alternatives.code.splitlines()
    alternatives.reject('AlternativeBindings', prefix='case 1: ', part=bad.split('...')[0], suffix='0')
    alternatives.roots('3', prefix='case (0,3):\n    ', part=good, after='    _ -> -1')
    ch('opt::just ((y, 0)').run('(5, 4, 9, 9)\n')
    ch('text: str ->').reject('InconsistentTypes')


def control(ch):
    ch('for x in 0..10').run(''.join(f'{i}\n' for i in range(11)))
    ch('for x in 0..<10').run(''.join(f'{i}\n' for i in range(10)))
    ch('if x == 10').run('', after='()')
    ch('if x == 3: last').run('0\n1\n2\n')
    ch("for 'outer").run('done\n', after='say "done"')
    ch('if x == 5: return').roots('5')
    ch('my find_negative').run('-2\n0\n', after='say: find_negative [1,-2,-3]\nsay: find_negative []')
    ch('my check x').roots('-1')
    ch("sub 'done").roots('42')
    ch("case 'count").run('done\n', after='say result')
    ch('my incremented').run('1\n', after='say incremented')
    ch('my pick c').run('(3, 8)\n', after='my $a = 3\nmy $b = 7\nincr (pick false &a &b)\nsay ($a,$b)')
    ch('&a::run 0').roots('1')
    for anchor, helpers in [('my a = f(g do)', 'my f n = n+1\nmy g k = k 0\nmy b = 41'),
                            ('my x = effectful do', 'my effectful k = k 0\nmy rest = 42')]:
        forms = ch(anchor)
        sugar, expanded = forms.code.split('// 同じ意味:\n')
        forms.roots('42', before=helpers, part=sugar, prefix='{\n', suffix='}')
        forms.roots('42', before=helpers, part=expanded)
