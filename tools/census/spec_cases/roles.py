"""Chapter 6. Keep metasyntax for proof obligations out of executable inputs."""
from . import Gap

ID = 'struct user_id { raw: int }\ncast(x: user_id): int = x.raw\ncast(x: int): user_id = user_id {raw:x}'
USER = ID + '\nmy id_value = user_id {raw:3}'


def cases(book):
    ch = book.chapter('06')
    definitions = ch("role Add 'a")
    add, index = definitions.code.split('\n\n')
    add_gap = Gap('role', 'Unsupported(TypeExpression)', " 'a")
    definitions.add(part=add, gap=add_gap)
    definitions.add(part=index)
    ch('role Pick').add()
    default = ch("role Eq 'a")
    default.run('true\n', part=default.code.split('...')[0], suffix='not (x < y or x > y)',
                after='say: (1).ne 2', gap=Gap('role', 'Unsupported(TypeExpression)', "'a -> bool"))
    ch('role Doc').add()
    ch("role Lift 'f").run('[1]\n', after='say xs')
    impl = ch('impl Add int')
    int_add, str_index = impl.code.split('\n\n')
    impl.add(before=add, part=int_add, gap=add_gap)
    impl.add(before=index, part=str_index, gap=Gap('role', 'Unknown("str")', 'str'))
    ch("struct box 'a { value: 'a } with:").run('42\n', before=index,
        after='my b = box {value:42}\nsay: b.index 0')
    ch('my twice(').run('8\n', after='say: twice 4')
    solver(ch)
    ch('my sq2').run('24\n', after='say: sq2 3 4')
    ch('role Types').run('7\n')
    ch('x.add y\n').roots('3', before='my x = 1\nmy y = 2')
    ref = ch('&n.add 1')
    cell, get, _, bad = ref.code.splitlines()
    ref.roots('0', before=cell, part=get, prefix='my read = ', after='read()')
    ref.roots('<closure>, 1', part=ref.code.split(bad)[0])
    ref.reject('InconsistentTypes', at='1')
    ch('my read = &n.get').run('2\n')
    choice = ch('x.label')
    choice.note = '要求型の違う四つの使用位置を併記。label の二つの実装は省略。'
    ch('cast(x: user_id): int = x.raw\ncast').run('7\n', after='my u:user_id = 7\nsay u.raw')
    files = ch('// ids.yu')
    ids, entry = files.code.split('// main.yu\n')
    files.run('42\n', files={'ids.yu':ids}, part=entry, after='say: f (user_id {raw:42})')
    ch('my id: user_id').roots('2', before=ID)
    ch('my n: int = x').add(before=ID+'\nmy c = true\nmy user_id_value = user_id {raw:3}',
                            warning='can be int or user_id')
    ch('use_int y').reject('InconsistentTypes', before='my c = false\nmy use_int(n:int) = n+1')
    shrink = ch("cast(x: box 'a)")
    box, _, unwrap, wrap, _ = shrink.code.splitlines()
    variable = Gap('cast', 'Unsupported(TypeExpression)', "'a")
    shrink.add(part=unwrap, before=box, gap=variable)
    shrink.reject('InconsistentTypes', part=wrap, before=box, gap=variable)
    shrink.note = '末尾の二つの型引数を持つ cast は宣言と本体を省いた模式例。'
    ch('my apply_to_id').roots('4', before=USER)
    ch('my p = (id_value').roots('(3, "a")', before=USER, after='q')
    ch('my e = []').roots('([], [])', after='(a,b)')
    ch('my ys: list user_id').run('1\n', before=ID, after='say ys[0].raw',
                                     gap=Gap('cast', 'InconsistentTypes', 'xs'))
    ch('path from path_err').add(before='error path_err:\n    missing str\nerror parse_err:\n    invalid str')


def solver(ch):
    # These are individual constraint systems, often with an implicit query
    # and metavariables in comments. Source-only diagnostics are still recorded.
    for anchor, description in [
            ("impl Foo 'a", 'where の大きさの比較。Display の実装本体と Foo の宣言は省略'),
            ("list 'a::item", '関連型の糖衣と展開結果を併記'),
            ("impl Show (box", '出力変数を別の子の入力に使う場合との対比'),
            ("impl R (list 'a) where", '未解決の出力を入力の根拠にしない例'),
            ('impl Container (list', 'Wrap と Container の需要の保留'),
            ("impl W (list 'x)", '子の需要に省略記号を含む例'),
            ("impl P (pair", '未解決の R を含む需要の保留'),
            ("impl Make (list", '匿名再帰型への需要を K2 で拒否'),
            ("impl Start", '子の出力が合わない場合の需要'),
            ("impl P int:", '引数なしの R の出力の衝突'),
            ("impl W (:{tick", 'pump と関連型の宣言がない K2 の例'),
            ("impl Pick ({x:", '未解決の W と record の区間の照合'),
            ("impl P (Foo", 'head の一致後に子の等式が矛盾する例'),
            ("impl Pair 'x 'x", '同一の需要に対する解決の停止性')]:
        ch(anchor).note = description + '。role 宣言と利用側の制約は本文で補足。'
