# 再帰関数群の単相化

[Lean で検証した断片](../../lean/Fresh/README.md#再帰関数群の単相化と実行) のうち、
純粋な再帰関数群とスカラーの呼び出し側を [Definitions::compile](src/recursive.rs) に渡すと、
Rust で型推論を行い、単相化したプログラムを返す。入力は `Link.Rec.Definitions` と
`Link.Uses []` に対応する構文木である。Yulang のソースから始める場合は
[Prelude::compile_scalar](src/effect/nominal/syntax/scalar.rs) を使う。

## Yulang の相互再帰を推論して実行する

[章2.1](../../spec/02-declarations.md) の `even` と `odd` を同じ再帰群として推論する。
次の例は `id` を整数と真偽値に使う。単相化した二つの入口は同じ `id` の本体を共有する。

```sh
mkdir -p target
cargo run -q --locked -p yu-core --features syntax --example run_scalar -- --emit > target/parity.json <<'EOF'
my even n = if n == 0: true else: odd (n - 1)
my odd n = if n == 0: false else: even (n - 1)
my id x = x
my n = 5
my r = id (n + 1)
id (even r)
EOF
cargo run -q --locked -p yu-core --no-default-features --features jit --example run_scalar -- --run 7 < target/parity.json
```

結果は `true`。最後の引数は再帰の深さの上限で、6 にすると `call depth exceeded` で停止する。
`--features jit` を外すと VM で実行する。[run_scalar](examples/run_scalar.rs) は
`--emit` と `--run` を使わずにソースを直接実行することもできる。その場合は
`--features syntax` または `--features syntax,jit` を指定する。

- 単引数の関数とリテラルの最初の束縛は宣言前にも参照できる。計算を伴う値の束縛は
  上から順に評価する。関数本体は引数、定数、引数から 1 を引いた値を返すか、
  それを渡す末尾呼び出しを行う。引数が 0 かどうかで二つの腕に分けられる。
- 呼び出し側は整数と真偽値、加算、整数定数の減算、ゼロ判定、`id (even r)` のような
  入れ子の呼び出しを扱う。[prelude](../../lib/std/prelude.yu) の二項演算子は宣言の右辺で
  呼ぶメソッドを調べ、使った位置で整数演算に解決する。一般の role の選択、複数引数、
  クロージャ、enum や handler を含む式には対応していない。
- [ModuleImage](src/mono/direct.rs) は呼び出し側、初期値、関数群の命令列、入口列、
  出力型を保存する。読み戻すときは型推論をやり直さず、各呼び出し先と引数型、結果型を
  入口列と照合してリンクする。
- [Lean の証明](../../lean/Fresh/README.md#入れ子になった単引数の呼び出し) は名前解決後の
  呼び出し側から始まり、型付けの存在とコード生成の同値、生成物の読み戻しと実行を扱う。
  構文木の変換、JSON と機械語は証明に含まない。
  [照合用の入力](../../lean/RunScalar.lean) で Lean と Rust の出力を比較する。

## リストの要素型と弱い中心

[Prelude::list_builder と list_literal](src/effect/nominal/syntax/list.rs) は
`my f x = [1, x]` のような単独の定義と、`[1]` のようなリスト式をそれぞれ解析する。
[Builder](src/interval/list.rs) は引数を参照するか、引数を使わずに入る型、すべての要素の位置を保持する。
前者の定義では `copies()` が真、`fixed()` が `["int"]` となる。型は `'a -> list ('a | int)` である。

1. `bind(center, argument)` は末尾の `[]` に由来する中心を一つ持つ。呼び出し側が新しい番号を
   割り当て、計算した同じ値の使用には一つの `Binding` を共有する。`[1]` の下界は `int` となる。
2. `require` は期待型が決まった時に、渡された互換性・変換の検査を各要素の元の位置で行う。
   union の全候補が通れば一つの型に固定する。エラーは呼び出し側で伝播する。
3. ファイル末尾で `finish` を呼ぶ。未決なら、変換なしで元の型を重複のない列にする。
   `[]` では列が空になる。これだけで外部に公開できる型が決まるとは限らない。

[テスト](tests/list_builder.rs) には `float`、`frac`、追加の型名、`list user_id` の構築位置がある。
引数に渡す型の識別子は固定の列挙を持たない。ソースの要素は整数、浮動小数点数、真偽値、
補間のない文字列、引数の参照に限る。

### ファイル内のリストの具体化と実行

[Prelude::compile_lists](src/effect/nominal/syntax/list/file.rs) は `syntax` feature で、
単引数関数とリストを束縛する宣言列、末尾の式を受け取る。式にはリスト、リスト名、
定数を渡す単引数呼び出しが書ける。文字列の実行は補間やエスケープのないものに限る。
関数の本体は上のリスト式である。型注釈の要素型は解決済みの一つの型名に限る。

```yulang
my e = []
my a: list int = e
my b: list str = e
my f x = [1, x]
my xs = f 2
my ys: list user_id = xs
xs
```

- `e` は使用ごとに具体化される。`xs` と `ys` は同じ一つの計算を共有する。
  `f` の本体が空リストであっても、適用結果には値制限がかかる。
- [Library](src/interval/list/program.rs) には追加の型名を `declare` で、
  選択済みの変換を `link` で渡せる。上の例には `int` から `user_id` への変換が必要である。
  呼び出し側が、複数段の経路を含む変換の選択と、成功時の目的型の表現を保証する。
  同じ型の間では変換を呼ばない。
- `Image::run` は計算を宣言順に実行し、最初の異常終了を返す。結果以外の計算では
  変換は実行し、要素を保存する配列は省く。`generalized()` は結果の空リストが
  一般化された値かどうかを示す。
- [RunLists](../../lean/RunLists.lean) から生成したソースを
  [照合器](examples/run_program/lists.rs) に渡す。型の和は重複と順序を除いて比較し、
  命令の要素は順序と重複を保ったまま比較する。一般の VM とネイティブコードの生成は対象外である。

## 分岐に文字列と never があるとき

[run_program](examples/run_program.rs) は最後の式の型を実行前に表示できる。

```sh
cargo run -q --locked -p yu-core --features syntax --example run_program -- --type <<'EOF'
my id x = x
my check b = if b: id "ok" else: builtin::abort "missing"
check false
EOF
```

結果は `str`。異常終了の枝は値を返さないため、`never | str` は `str` になる。
`-- --type` を外すと実行し、この入力では標準エラーに `missing` を出して終了する。
両腕が異常終了なら型は `never`。一方の腕を整数に、もう一方を文字列にすると `int | str` になる。

[Prelude::compile_program](src/effect/nominal/syntax/branch.rs) は単引数関数、相互再帰、
順に評価する値束縛、非末尾呼び出し、整数の `+`・`-`・`==`、通常の文字列補間、
相互参照する関数からのモジュール内の値の捕捉、`if`、真偽値の二腕の `case`、下記の enum の `case` を扱う。
一般のクロージャとユーザー定義の表示変換は対象外。再帰群をまたぐ呼び出しでは
[型の上下限と引数から結果への依存](src/recursive/branch/infer.rs) を使う。
[VM](src/recursive/branch/vm.rs) はタグ付きの値を使い、入口を含む呼び出しの深さを制限する。

### リストの添字から分岐や呼び出しへ渡す

```sh
cargo run -q --locked -p yu-core --features syntax --example run_program <<'EOF'
my f x = [1, x]
my down n = if n == 0: 1 else: down (n - 1)
my xs = f 42
my ys = xs
ys[down 3] + xs[0]
EOF
```

推論結果は `int` で、実行すると `43` を返す。[ソースからの変換](src/effect/nominal/syntax/branch/lists.rs)
は要素を順番に評価してフレームに保存する。関数の引数は、使う回数によらず一度評価する。
別名には同じ開始位置と要素数を渡す。`my pick i = [1, "x"][i]` のように関数の中で
直接読み出すこともできる。添字が定数の場合も、すべての位置を含む要素型を使う。

[推論](src/recursive/branch/compile.rs) では同じ範囲に対する制約の起点を共有する。
[読み込み](src/recursive/branch/specialize.rs) は整数添字、範囲、要素の型を再検査する。
読み出しは添字の整数変換に成功すればフレームへの一度のアクセスと値の複製で済む。
範囲外なら [標準ライブラリ](../../lib/std/list.yu) のメッセージで異常終了する。
[実行テスト](tests/union_index.rs) は保存したプログラムも検査する。

ここでリストを作れるのは束縛の右辺と、関数本体または末尾で直接添字を付ける式である。
構築したリストの用途は別名と添字に限る。要素はこの VM の整数、真偽値、文字列である。

### 別名から構築位置へ型注釈を伝える

```yulang
my e = []
my a: list str = e
my b: list int = e
my f x = [1, x]
my xs = f 42
my previous = xs[1]
my ys: list int = xs
previous + ys[0]
```

`run_program` はこの入力から `int` を推論して `43` を返す。束縛の型注釈は
`int`・`rat`（別名 `frac`）・`float`・`str`・`bool`・`never` と、これらを要素型とする `list` を扱う。
スカラーの `as` は単一の値、丸括弧で囲った式、束縛したリストの添字に使える。
注釈は公開型を決める。例えば `my v: int = b[0]` の型は `int` で、実行は範囲外の異常終了となる。

[別名の解決](src/effect/nominal/syntax/branch/annotations.rs) はリストの注釈があるときだけ
束縛の列を調べる。別名の参照元を記録し、後の要求も最初の構築にまとめる。
裸の `[]` とその未注釈の別名は使用ごとに具体化する。呼び出しの結果なら空でも
同じ束縛のすべての要求が一致する必要がある。要素は構築するときに一度ずつ検査し、
空なら読み出し側に公開型を付ける。[命令生成](src/recursive/branch/compile.rs) では
数値の変換を必要とする注釈に `Cast` を発行する。[Lean の定理](../../lean/Fresh/UnionAnnotation.lean) は
要素の変換と、表現の変換を伴わない注釈の消去を扱う。
`compile_lists` にあるユーザー定義の変換、リストを引数や戻り値として渡す一般の呼び出し、
関数の引数や戻り値の宣言への注釈はこの入口にまだ接続していない。

### 数値の部分型と実行

[§4.1](../../spec/04-types.md) の `int <: rat <: float` に従う。
[Union](src/recursive/branch/infer.rs) は入口を選ぶために実際のタグを残す。
`join` はタグを集め、`lub` と `meet` は公開型の和と積を計算する。
例えば `if b: 1 else: 1.5` の公開型は `float` であり、真の腕で整数値を保持できる。
`float` を要求する演算や注釈では値を変換する。

```yulang
my half = 1 / 2
my add x = half + x
my q: frac = add 1
q * 0.5
```

`q` は正確な有理数 3/2 で、最後の積は binary64 の 0.75 になる。
[精度の推論](src/recursive/branch/infer/precision.rs) は SCC 内の呼び出しと外部のスキームを
接続した時点で行う。引数から結果に大小関係を置き、整数の除算にも結果の下限 `rat` を置く。
等値比較では引数だけを拡張する。精度は各位置で高々二回上がる。
選んだ演算を命令に記録してから、通常の上下界の伝播を行う。
広い数値型の根拠がない `x + 1` は整数演算を選ぶ。任意の数値に多相な role の解決は残る。

[数値命令](src/recursive/branch/numbers.rs) は整数と有理数のゼロ除算で
`Exit::Abort` を返す。IEEE 754 の無限大、符号付きゼロ、NaN を含む浮動小数点値は
64 ビットの符号なし整数、約分済みの有理数は十進文字列二つの組で保存する。
[照合用の表示](../../lean/Fresh/Number.lean) は有限の `float` を正確な十進展開で出力する。
言語の表示書式の決定は [§3.1](../../spec/03-expressions.md) に従う。

### 空リストを返す呼び出しと初期化順

```yulang
my read i = xs[i]
my xs = empty 1
my v = read 0
my empty x = []
my a: list int = xs
v
```

`xs` の要素が空なら、関数 `read` は外側のフレームを読み出さずに添字を検査できる。
上の例は型 `int` で実行時に範囲外となる。`my v = read 0` を `xs` の初期化より前に置くと
`BeforeInitialization("xs")` になる。裸の `my xs = []` なら前方参照してよい。

[初期化順の検査](src/effect/nominal/syntax/branch/initialization.rs) は、
計算する値束縛があるファイルで名前解決時に呼び出しを記録する。
各関数が直接参照する計算のうち最も遅い初期化位置を保持し、計算する束縛の順で
呼び出し先をたどる。一つの関数の辺を展開するのは最初の一度だけである。
[Lean の探索回数の上限](../../lean/Fresh/Initialization.lean) は参照関係を与えた後のものである。
関数から後続の計算を参照できても、初期化前の呼び出しは未実行の分岐内を含めて拒否する。

### 初期化した値を再帰関数で使う

```yulang
my down n = if n == 0: x + x else: down (n - 1)
my x = 20 + 1
my answer = down 2
answer
```

型は `int`、結果は `42`。初期化式を含め、各入口の深さ制限は独立である。
`down` の末端で `x` を二度読むのに呼び出し枠を消費しない。この例では深さ 4 で足りる。

- モジュール内の計算済みの値を別の関数が読む場合、[コンパイラ](src/recursive/branch/compile.rs)
  は先頭フレームの値の束縛を、宣言順の非公開の入口に分ける。型推論では各読み出しが
  同じ入口の `bool` への適用を参照する。[Lean のスカラーの証明](../../lean/Fresh/UnionCapture.lean)
  では引数を `false` とし、保存済みの値の読み出しに置き換えられることを示した。
- [実行器](src/recursive/branch/vm.rs) は外部から実行を始めるたびに初期化式を順に一度ずつ実行し、
  スタックの先頭に結果を保持する。未使用の値による異常終了も残る。`Capture` は固定位置から値を複製し、
  `CapturedIndex` はその範囲内の要素を読む。値の複製費用は値の表現による。
  [保存形式](src/recursive/branch/image.rs) の `initializers` は末尾の非公開の本体数で、
  0 なら省く。読み込み時に入口、読み出し可能な範囲、呼び出し経由の初期化順を検査する。
- リストは同じ要素範囲を参照する別名と関数の間で、[要素の型制約](src/recursive/branch/compile/capture.rs)
  を共有する。推論用の行には範囲ごとに各要素への辺を一度だけ足す。実行用の本体は増えない。
  [Captured.verified](../../lean/Fresh/UnionCapturedProgram.lean) は名前解決後のスカラー式と
  リストの要素範囲を入力とし、型付けとの同値、探索回数、保存と復元後の実行をまとめる。
  [照合](../../lean/RunUnion.lean) では、型、呼び出し先、実行結果に加えて
  [Rust が保存した](examples/run_program/check.rs) 初期化式の数、捕捉する位置と要素範囲を比較する。
- タグ付きの値を捕捉する場合は [Returns.Cells.end_to_end](../../lean/Fresh/UnionReturnStartup.lean)
  が初期化と再帰群の型付け、出力する入口、実行結果を結ぶ。初期化専用の入口を真偽値の一つに
  絞っても、分岐先に渡るタグと中身を保つ。照合では `opt` と `result` の各入口について、
  親と型引数ごとの列、読み出す位置、保存前後の実行結果を比較する。
  [Returns.Program.end_to_end](../../lean/Fresh/UnionProgramProof.lean) の `linked` は、
  同じ role と handler の選択、同じ公開関係で、初期化順ごとの全入口を説明する。
  [照合](examples/run_program/check.rs) は各関数番号を整数・真偽値・文字列で呼び、
  初期化後の返り値と非公開の関数や引数型の合わない呼び出しの拒否も検査する。
  構文木からの変換と Rust の実装自体は形式検証の対象外である。

### enum の型引数を再帰関数の戻り型から推論する

```sh
cargo run -q --locked -p yu-core --features syntax --example run_program -- --type <<'EOF'
my walk n = if n == 0: "done" else: walk (n - 1)
my get v = case v: nil -> builtin::abort "missing", just x -> x
get (just (walk 3))
EOF
```

推論結果は `str`。実行すると `done` を返す。入力を `get nil` に変えると結果の型は
`never` となり、実行時に `missing` で異常終了する。各呼び出しでは型引数ごとに新しい区間を作る。
[同じ型引数を持つタグの例](tests/union_cases.rs) では、選択されない腕からも上界が伝わる。

[構文の変換](src/effect/nominal/syntax/branch/dispatch.rs) は、単引数関数が引数を直ちに
`case` で分解する場合と、呼び出し側に直接書いた `case` を扱う。対象は引数なしのタグ、
型引数を一つ受け取るタグ、その構築式を選ぶ `if`。prelude の `opt` と `result` に加え、
`enum` と `use` をファイル先頭に置ける。複数の型引数を持つ宣言も使える。
腕で外側の局所変数を捕捉する場合や、腕の未処理の要求を呼び出し元に渡す場合は対象外である。

[各関数の表](src/recursive/branch/cases.rs) はタグごとに先頭の腕を保存し、
[制約の生成](src/recursive/branch/compile.rs) は全腕を検査する。
型検査にだけ必要な呼び出しには、保存した命令も呼び出し先の番号も要らない。
[Lean の型判断](../../lean/Fresh/UnionCase.lean) は腕を関数にして番号を割り当てた後から始まる。

### enum を受け取る関数を別々の型で使う

[Prelude::compile_consumer](src/effect/nominal/syntax/branch.rs) は単引数関数の名前で終わるソースを受け取る。

```yu
my get v = case v: nil -> 0, just x -> x
get
```

[Consumer](src/recursive/branch/consumer.rs) を一度作ると、`bind(&[Union])` で型引数を選べる。
`int` では結果が `int`、`str` では `int | str`、`never` では `int` となる。
`result 'a 'b` には宣言順に二つの型を渡す。使われない引数も個数に数える。
`Instance::run` は親、タグ、値の有無と型を検査する。各腕の本体や入口はすべての使用で共有する。
`Consumer::image` は各腕を含む関数群の命令列で、具体化に使う表の保存は含まない。

最初に引数を `case` で分解する関数が対象である。この入口ではトップレベルの計算を伴う
初期化や、処理されていない effect を持つ腕を拒否する。
[使用例](tests/union_consumer.rs) には、呼び出し側で handler を選択する腕と再帰する腕もある。

### 再帰関数から enum を返して束縛する

```sh
cargo run -q --locked -p yu-core --features syntax --example run_program <<'EOF'
my pick x = if x == 0: nil else: if x == 1: just x else: pick (x - 1)
my get v = case v: nil -> 0, just n -> n
my a = pick 4
(get a) + (get a)
EOF
```

結果は `2`。`pick 4` が返す `opt::just 1` を一度だけ計算し、二つの `get` が同じ値を読む。
最後の式を `a` に変えると、`--type` で `opt int`、実行時に `opt::just 1` を得る。

[戻り値の判定](src/recursive/branch/shape.rs) は、関数と束縛ごとに基本型か enum の親を求める。
分岐、前方参照、再帰を通じて確定した情報を伝え、各辺を高々一度たどる。続く区間推論では、
型引数ごとに下界と入力からの依存を保持する。入力からの到達性を関数ごとに一度計算し、
全ての型引数で共有する。`Program::projections` で各区間、`Image::result_type` で
入力を一つの基本型に固定したときの戻り型を読める。
[Lean の定理](../../lean/Fresh/UnionHeadProgram.lean) は、番号とタグの分岐先が解決された式から
戻り値の親を推論し、型引数の推論と実行までを扱う。親を決める情報が S 個、伝播の辺が E 本なら、
作業リストからの取り出しは [S + E 回以下](../../lean/Fresh/UnionHeadCost.lean) となる。
[Rust のテスト](src/recursive/branch/shape/tests.rs) は、三つの位置の間の全ての有向グラフについて、
各位置の初期情報を未確定、スカラー、二種類の親から選び、到達可能性による解とこの上限を検査する。
Rust の構文木からグラフへの変換と Lean との同値性は未証明である。

関数の通常の引数と各タグの中身はスカラーに限る。enum を引数に取る関数は、上記のように
直接 `case` で分解する形を扱う。実行時の [分岐](src/recursive/branch/compile/dispatch.rs) は
タグごとに一つの呼び出し番号を持つ。構築時に分岐先が確定する場合はタグの保存を省く。

### 再帰関数の中で effect 行から method を選ぶ

```sh
cargo run --locked -q -p yu-core --features syntax --example run_program <<'EOF'
act ask:
    our choose: bool -> int
    our run(x: [ask] _) = catch x:
        choose true, k -> k 7
    our finish(x: [ask] _) = catch x:
        choose b, _ -> 8
my f n = if n == 0: ({ask::choose true; ask::choose true}.run.finish) else: f (n - 1)
f 2
EOF
```

結果は `8`。最初の要求を `7` で再開すると、二度目の要求は外側の `finish` に届く。
一回だけの `(ask::choose true).run.finish` なら結果は `7` になる。
[method の探索](src/effect/nominal/syntax/branch/methods/chain.rs) は各段階で残った行を使う。
同じ親の複数の操作は一候補にまとめ、同名の候補を持つ異なる親が残ると曖昧エラーになる。
`ask::run(ask::choose true)` のように明示しても、[捕捉の許可](src/effect/nominal/syntax/branch/methods/handler.rs) は検査する。

この入口では冒頭の型引数のない `act`、真偽値を渡し自然数で再開する操作、
`[ask] _` または `[_] _` を取る単引数の handler を扱う。操作の列や真偽値リテラルで二つの操作を
選ぶ `if` も receiver にできる。handler の腕は外側の変数を参照できない。処理後に行が空になり、
整数か真偽値を返す計算が対象である。実在する field と混在する探索は対象外。`compile_program_with_fuel` では一回の計算に使う
handler VM のステップ数を指定できる。`compile_program` の既定値は 65,536 である。

### role の関連型と effect method

```yulang
role Decode 'a:
    type value
    our a.decode: value
impl Decode int:
    type value = bool
    our n.decode = n == 0
act ask:
    our choose: bool -> int
    our decode(x: [ask] _) = catch x:
        choose b, _ -> 42
    our run(x: [ask] _) = catch x:
        choose b, k -> k(0)
    our finish(x: [ask] _) = catch x:
        choose b, _ -> false
(ask::choose true).decode.run.finish
```

この例では `Decode int` の `value` は `bool` になる。`decode` は同名の
`ask::decode` より先に選ばれ、要求が残る。`run` が `0` で再開すると
`0 == 0` が評価され、結果は真になる。明示した `ask::decode(ask::choose true)` は
再開せずに `42` を返す。

[宣言の検査](src/effect/nominal/syntax/branch/methods/role.rs) はファイル冒頭の
`act`、`role`、`impl` をまとめて読む。ここでは名前なしの入力が一つ、関連型が一つで、
各メソッドは受け手だけを取ってその関連型の値を返す。具体的な入出力に使える型は
この VM の `int` と `bool`。関連型の既定値と、`impl Decode(int, value = bool)`
の書き方にも対応する。実装本体は純粋な式に限る。
[テスト](tests/union_roles.rs) には複数のメソッドの整合性と再帰関数の出口の例がある。
role 本体の `where 'a: R` で同じ入力を要求するときは、間接的な前提も含め、
各 role にその入力の `impl` が一つあることを呼び出し時に検査する。
宣言の収集後、[Requirements::blocked](src/method/demand.rs) が入力型ごとに
前提を満たさない role から依存元へ失敗を伝える。成功時はこの表を引くだけでよい。
どの前提が欠けたか、または曖昧だったかを報告するときだけ、呼び出し元から前提をたどる。
[Lean の証明](../../lean/Fresh/EffectRoleRequirements.lean) は同じ前提を
呼び出し元からたどる判定と合否が一致し、生成物も一致することを示す。
型変数のままの receiver に対する一般化、引数を変換する `where`、`impl` 本体の前提は未接続である。

### 同じ継続を二度試す

```yulang
act ask:
    our choose: bool -> int
    our search(x: [ask] _) = catch x:
        choose b, k -> k(0) or k(1)
    our finish(x: [ask] _) = catch x:
        choose b, _ -> false
my test n = if (ask::choose true) == 0: false else: true
(test 0).search.finish
```

最初の再開は偽になるので、同じ継続に `1` を渡して真を得る。`search` 自身は再開後の
操作を捕捉しない。再開後に残りうる `ask` を外側の `finish` で閉じる。
[腕の変換](src/effect/nominal/syntax/branch/methods/reply.rs) は、
`if`、局所的な `my`、逐次実行、計算した値での再開を扱う。
[テスト](tests/union_methods.rs) では右辺から別の操作を送る場合も調べる。

[標準の演算子](../../lib/std/prelude.yu) の `not` は prefix であり、
`and` と `or` は左右に独立した条件を置く。右辺の型と行は静的に検査し、
実行時は左辺だけで答えが決まれば右辺を省く。Rust のこの入口で扱える操作の型は
`bool -> int` に限られ、標準の `junction` の自動挿入は未接続である。

### 相互再帰から返ってくる操作を呼び出し側で処理する

```sh
cargo run --locked -q -p yu-core --features syntax --example run_program <<'EOF'
act ask:
    our choose: bool -> int
    our run(x: [ask] _) = catch x:
        choose true, k -> k 7
    our finish(x: [ask] _) = catch x:
        choose b, _ -> 8
my left n = if n == 0: request true else: right (n - 1)
my right n = if n == 0: ({ask::choose true; ask::choose true}) else: left (n - 1)
my request b = ask::choose b
(left 2).run.finish
EOF
```

結果は `7`。`left 1` なら `right` の二度目の要求が `finish` に届き、結果は `8` となる。
[呼び出しの依存関係](src/effect/nominal/syntax/branch/producers/graph.rs) をたどり、
両方の分岐と継続から届く要求を集めてから method を選ぶ。関数の中で一部を捕捉した場合は残った要求を渡す。
[変換](src/effect/nominal/syntax/branch/producers.rs) は同じ関数への同じ method 列を共有し、
異なる列を使うときは別の関数番号を割り当てる。再帰する呼び出しはそのまま残る。
[Lean の定理](../../lean/Fresh/UnionTailProgram.lean) の入力は番号を割り当てた後の関数群である。

末尾では操作、操作の列、未処理の要求を返す関数への呼び出し、自然数・真偽値リテラル、
これらの `if` と真偽値の `case` を扱う。単独の操作には引数や比較式の真偽値を渡せる。
上の例の最後の式を次の二行に置き換えると、`left` から戻った後の比較が継続に入る。

```yulang
my check n = (left n) == 0
(check 2).run.finish
```

`k 7` で再開すれば比較が実行され、結果は `false` となる。`check 1` では
二度目の要求に対して `finish` が再開せずに `8` を返し、比較も実行されない。
どちらも推論結果は `int | bool` である。

[継続](src/effect/nominal/syntax/branch/producers/frames.rs) には、ゼロとの比較、
後続の操作の列、真偽値で分岐してリテラルまたは操作を返す処理を置ける。
[番号の割り当て](src/effect/nominal/syntax/branch/producers/plan.rs) では
同じ関数と保存列の組を一度だけ展開し、保存列の共通部分を共有する。
元の呼び出しグラフで入口から到達できる各 SCC の内部では保存列を増やせない。
[Lean の有限性判定](../../lean/Fresh/UnionFrameBound.lean) は、この条件が関数と保存列の組の
有限性と同値であることを示す。Lean は辺ごとに戻り道を調べ、Rust は SCC の番号を比較する。
Rust の構文木からこのグラフへの変換と番号割り当ての正しさは未証明である。
この条件を満たす場合も、異なる保存列の数は分岐経路に応じて増え得る。
[探索回数の上限](../../lean/Fresh/UnionTail.lean) は文脈別に展開した後の辺数を使う。

再帰ごとに長くなる継続、局所変数を参照する継続、未処理の要求を返す関数を利用しない場合、
呼び出し先から返った要求を複数の関数に分けて段階的に処理する場合は未対応である。

### 基本型ごとに具体化したプログラムを保存する

```sh
mkdir -p target
cargo run --locked -q -p yu-core --features syntax --example run_program -- --emit > target/union-example.json <<'EOF'
my id x = x
my copy x = id x
my pick b = if b: "ok" else: 123
copy (pick true)
EOF
cargo run --locked -q -p yu-core --no-default-features --example run_program -- --run 3 < target/union-example.json
```

結果は `ok`。`--run` は構文解析器、ソース、型推論の環境を使わない。
`pick` は真偽値の入口だけを持つ。戻り型が `int | str` なので、呼び出し側は値の種類を見て
`copy` の入口を選ぶ。`copy` の中で呼ぶ `id` の入口は引数型ごとに確定している。

[Image](src/recursive/branch/image.rs) は関数ごとに命令列を一つ持つ。各入口は戻り型と、
命令列の呼び出し箇所に順に対応する番号を持つ。関数 `i` の入口番号は整数が `6i`、
真偽値が `6i+1`、文字列が `6i+2`、有理数が `6i+3`、浮動小数点数が `6i+4`。
`6i+5` は値の種類を使う呼び分けを表す。旧形式の入口が三つのファイルは再生成が必要となる。
JSON では順に 1、2、4、8、16 としてビット集合を作る。
スカラーの入口は `returns` にこの集合を持ち、空集合は `never` を表す。enum の入口は
`nominal.owner` が親番号、`nominal.columns` がビット集合の列で、`returns` は 0 に固定する。
列の先頭は引数なしのタグを扱う内部用の真偽値で、後続は宣言順の型引数である。
`layouts` がタグと列の対応を保持する。入口の `null` はその引数の型を受け付けないことを示す。

[具体化](src/recursive/branch/specialize.rs) は各本体を許される引数型ごとに一回ずつ、最大五回走査する。
分岐では片方の戻り型だけを保存し、もう片方を計算してから合流させる。明示的な異常終了の
[後続命令の除去](src/recursive/branch/compact.rs) と分岐先の付け替えも線形走査で済む。
読み戻す際には同じ型の走査で、全入口の呼び出し先、スタック、分岐、戻り型を検査する。
handler の [命令と腕の列](src/recursive/branch/action/tape.rs) は後置記法で保存する。
操作の数が増えても、命令木の深さに従って JSON の配列が入れ子になることはない。
読み戻すときは命令の引数や腕の並びを復元して、値の型と残余行を再検査する。
以前の形式で保存した命令木も読み込める。

[Lean の証明](../../lean/Fresh/UnionPacked.lean) は具体化した入口と本体の共有を扱う。
[Lean と Rust の照合](../../lean/RunUnion.lean) は受理・拒否、入口ごとの型と呼び出し先、
handler の命令列、保存前後の値・異常終了・実行上限を比較する。外側の関数では Lean は後置記法、
Rust は分岐先の番号を使う。Rust の命令表への変換と外部ファイルの検査は
形式検証の対象外。上の整数・真偽値用の `ModuleImage` と形式が異なり、こちらは VM で実行する。

## Yulang の enum と case を試す

`syntax` feature を有効にすると [syntax::compile](src/effect/nominal/syntax.rs) が
`yu-syntax` の構文木から [名前付き enum の推論器](src/effect/nominal.rs) を呼び出す。
[run_enum](examples/run_enum.rs) は標準入力から宣言と一つの `case` を読み、VM の実行結果を表示する。

```sh
cargo run --locked -q -p yu-core --features syntax --example run_enum <<'EOF'
enum opt 'a = nil | just 'a
case just 42: nil -> 0, just x -> x
EOF
```

この例の結果は `42`。`just` と `nil` は [prelude](../../lib/std/prelude.yu) の
`pub use opt::*` で公開され、最初の宣言を省略しても使える。
`nil` の腕を削ると、入力が `just 42` でも `missing case for opt::nil` となる。
`case just (\x -> x): nil -> 0, just f -> f 8` の結果は `8` になる。

- [Prelude::load](src/effect/nominal/syntax/prelude.rs) は Yulang で書いた公開宣言を解析し、
  同じモジュールを複数の入力で共有できる。標準版はプロセス内で共有する。
  `Prelude::default()` は空の環境を作る。二つの glob が異なる constructor を
  同じ名前で公開する場合、裸の名前を使った位置で初めて曖昧性を報告する（[章2.4](../../spec/02-declarations.md#L172)）。
- `opt` と `result` の constructor は prelude から参照できる。独自の enum は
  `color::red` のように修飾するか、宣言の後に `use color::*` を置く。
  未解決の裸の名前はパターンでは束縛になり、後続の到達不能な腕には警告が付く。
- この入口では引数なし、または宣言した型引数を一つ取る constructor を扱う。
  scrutinee には条件分岐を使える。値は非負の十進整数（u64）、真偽値、
  引数か定数を返す閉じた単引数 lambda に限る。腕は定数、取り出した値、
  取り出した関数への定数の適用を扱う。全体を束縛するパターンはその値を使わない場合に限る。
- [Lean の証明範囲](../../lean/Fresh/README.md#名前付き-enum-の構築と-case) は名前解決後から始まる。
  構文木の変換と Rust の実装はテストで検査する。この入口には guard、再帰型、
  record、外部操作、再帰関数群の単相化や Cranelift への出力は含まない。

## prelude の多相フィールドを調べる

[prelude](../../lib/std/prelude.yu) の `ref` は [章4.6](../../spec/04-types.md) に従って
`run` 一つを持つ。名前の解決には [Prelude::field](src/effect/nominal/syntax/prelude.rs)
を使う。通常の `struct` と `type … with:` 内の `struct self` を同じ経路で読み、
型引数の位置と field 内の行変数を宣言時に決める。

```yulang
pub type ref 'e 'a with:
    struct self:
        run: ('a -> ['f] 'a) -> ['e, 'f] ()
```

`field("ref", "run", &[Effects(e), Value(Hole(7))])` から得た
[Field](src/effect/field.rs) に対し、コールバックの型と行を渡して `apply` を呼ぶ。
格納型の変数 7 は共有される。要求される値の制約は各回二つで、
同じ `interval::Problem` に追加して初期値や読み出しとまとめて解く。
行は各回の最小解を返す。構築時の行検査では `result().admits(&body)` を使う。
[テスト](tests/field_syntax.rs) は同じ規則を異なる宣言にも適用する。

この入口はコールバックを一つ取る field を対象とする。コールバックの入力と出力は
struct の型引数、field の結果は型引数または `()`、行は変数の和に限る。
受け手の型引数とコールバックの型、操作の印は呼び出し側から与える。
この API だけでは参照の構築や更新を実行しない。局所参照をまとめて処理する例は
[run_local](examples/run_local.rs) を参照。

### コールバックを単相化して実行する

[Prelude::compile_callbacks](src/effect/nominal/syntax/callbacks.rs) は受け手の束縛、
nominal 型の名前と型引数、外側の区間制約を受け取る。次の入力では、
受け手 `&r` の型を `ref 'e 'a` とし、外側で `'a ≤ int` が必要だとする。

```yulang
&r.run (\v -> v)
&r.run \_ -> 42
&r.run(\n -> n)
```

2 番目の呼び出しから `int ≤ 'a` が加わる。3 回分を一緒に解くと
`'a` は `int` になり、[Calls::image](src/effect/field/callbacks.rs) は
3 つの `int → int` の入口と、引数を返す命令、42 を返す命令を出力する。
同じ field の型引数の代入は一度、本体の命令は同じものを共有する。
受け手の field の位置は `slots()`、呼び出しに残る行 `'e` は `effects()` から取得できる。

この入口の対象は引数・整数・真偽値のいずれかを返す閉じた単引数 lambda である。
得られた解の入出力が `int` か `bool` なら、既存の VM と Cranelift に渡せる。
書き込みだけで `int ≤ 'a` が付いても `'a = any` は解である。
解がスカラーに決まらないとき、型検査の結果は使えるが `image()` は該当の呼び出し位置を返す。
[実行例](tests/callbacks.rs) はコールバックの実行結果を次の入力として渡す。
受け手の関数本体や局所 handler の実行は含まない。

```sh
cargo test --locked -p yu-core --features syntax,jit --test callbacks
```

## 局所参照の更新と読み出しを実行する

```sh
cargo run --locked -q -p yu-core --features syntax,jit --example run_local <<'EOF'
my $a = 7
my &b = &a
&b.run (\v -> v)
&b = 42
$a
EOF
```

別名 `&b` から更新した値を `$a` で読むので、結果は `42` になる。
`--features syntax` なら VM で実行する。コマンドの `run_local` の後に
`-- --image` を付けると、実行前の単相化した命令列が JSON で得られる。
この例の本体は定数 42 を返す一命令で、実行時の参照の割り当てや handler の探索はない。

[prelude](../../lib/std/prelude.yu) に状態を渡して再開する handler、
`ref` の構築関数、更新の途中で抜けて値を返す `get` を記述している。
[§4.6](../../spec/04-types.md) に従い、コールバックが呼ばれた時点で `sub::return a`
により値を取り出す。`run` がそのまま終了したときだけ、次の式で異常終了する。

[Prelude::local](src/effect/nominal/syntax/local.rs) は、呼び出し側が
`Bindings` で指定した宣言を解決し、実際の操作の型、捕捉する腕、構築関数と
読み出しの本体を調べる。型が一致するだけではコールバックが実行される保証はない。
[Scope::compile](src/effect/nominal/syntax/local.rs) は初期値、各更新、読み出しの
制約を一つの型区間で解く。操作を [Fold](src/effect/fold.rs) に順に渡し、
未処理の要求があれば閉じた命令列の出力を拒否する。
[テスト](tests/local.rs) では再開時の状態を変えた場合と、浅い継続をそのまま再開した場合も調べる。

対象は一つの参照、別名、整数または真偽値の代入、引数か定数を返す閉じた更新、
最後の一度の読み出しに限る。`&a::run 7 (\&a -> { &a = 42; $a })` も同じ経路を通る。
複数の参照、任意の式や handler、一般の第一級の参照はこの入口の対象外である。
[Lean の証明](../../lean/Fresh/README.md#struct-の-rank-2-フィールド) は
名前解決後の操作列と制約を扱う。

### 失敗を値として返せない場合

[Scope::specialize](src/effect/nominal/syntax/local.rs) は次のような独自の field も扱う。

```yulang
my r = ref { run: \f -> { f 42; f 7; () } }
r.get()
```

最初の呼び出しで 42 を返す。両方の引数を型検査する。
本体が `\_ -> ()` の場合は、[prelude](../../lib/std/prelude.yu) が指定した
メッセージを標準エラーに出して終了する。リストリテラルでも `[10, 20][1]` は 20、
`[10, 20][-1]` は異常終了となる。添字には任意精度整数を使う。
要素とコールバックの引数は非負の十進整数（u64）か真偽値に限る。

[終了結果](src/fatal.rs) はホストが受け取る。Yulang の effect 行には何も加えず、
`catch` や `wrap` には渡さない。これらの閉じた式ではコンパイル時に経路が決まるため、
`--image` は異常終了を `{"Abort":"…"}` と出力する。その場合、実行時にホストが
メッセージを出して終了コード 1 を返す。Cranelift に渡すのは正常なスカラー命令列だけである。

### リストの添字アクセスを定義する

[標準ライブラリの list.yu](../../lib/std/list.yu) に `Index` の宣言と整数添字の実装がある。
`builtin::list_get` の戻り値は `opt` である。`case` のどちらの腕で値を返すか、
どのメッセージで異常終了するかを Yulang で指定する。

```yulang
impl Index (list 'a) int:
    type value = 'a
    our xs.index i = case builtin::list_get xs i:
        opt::just x -> x
        opt::nil -> builtin::abort "index %{i} out of bounds for length %{builtin::length xs}"
```

[ビルド時の変換](build/index.rs) は `yu-syntax` でこのモジュールと prelude を解析し、
`opt` の二つの constructor、腕の網羅性、引数と束縛を検査する。
対応するのはこの role と impl の形、要素の返却、整数添字と長さの文字列補間、
`builtin::abort` に限る。未対応の式はビルドエラーになる。
[テスト](tests/index_library.rs) は宣言順、腕、補間式を変更して変換を調べる。

[ホストの list_get](src/fatal.rs) は整数を配列の位置に変換し、安全な添字アクセスで
要素があれば借用して返す。生成した分岐は Rust の `Option<&T>` を直接使い、
範囲外のメッセージは失敗時だけ組み立てる。`yu-syntax` はビルド時の依存先で、
実行時にソースを読む機能は引き続き `syntax` で選ぶ。一般の role 辞書の生成や
この変換器の正しさの証明は含まない。

### 自作の関数で異常終了を選ぶ

`run_local` は一つの関数と一回の呼び出しも受け付ける。次の例は標準エラーに
`index 2 is missing` を出力して終了コード 1 で停止する。最後の行を
`require (just 7) 2` にすると、標準出力に `7` を出力して正常終了する。

```sh
cargo run --locked -q -p yu-core --features syntax,jit --example run_local <<'EOF'
my require v i = case v:
    opt::just x -> x
    opt::nil -> builtin::abort "index %{i} is missing"
require nil 2
EOF
```

[腕の変換](src/effect/nominal/syntax/case_table.rs) と
[異常終了の引数の解析](src/effect/nominal/syntax/message.rs) は標準の `Index` と共有する。
先頭引数の構築子は呼び出し時に既知とし、構築子の中身と追加の実引数は整数
（`u64` に収まる非負値）または真偽値に限る。腕は中身、追加の引数、同じ範囲の定数を
返すか、`builtin::abort` を呼ぶ。補間には腕の束縛と追加の引数を使える。
書式指定、エスケープ、任意の `Display` 実装には対応していない。

[Prelude::compile_cases](src/effect/nominal/syntax/cases.rs) は同じ関数の独立した呼び出しを
一括で検査し、呼び出しごとのコードまたは停止結果を返す。各呼び出しには個別の要求型を渡し、
共通の型変数に対する制約は一度に解く。腕の数に比例する走査は定義時に行い、
型引数と追加の引数ごとに返り値に使うかを記録する。呼び出し時に調べるのは構築子の
パラメーターと追加の実引数であり、実行する腕はタグから直接選ぶ。型制約は先行する腕に
隠れた腕も含めて集める。[証明範囲](../../lean/Fresh/README.md#名前付き-enum-に対する関数の特殊化)
と [ソースからの照合](examples/run_cases.rs) を参照。

### 実行時に値を渡す

[Prelude::case_function](src/effect/nominal/syntax/cases/dynamic.rs) は enum の宣言と
関数一つを読み、腕の束縛と結果に必要な型引数・追加引数を解決する。
`Function::specialize` は型引数、追加引数の型、結果の要求型と外側の制約から
[単相コード](src/effect/nominal/runtime.rs) を生成する。この時点でタグと値は不要である。
型引数と追加引数の表現は `int` と `bool` に限る。両者は異なる位置に共存できる。
実行時の整数は多倍長で、JIT が扱える範囲を超えれば VM で実行する。

次の例は `opt int` と `int` を受け取る関数を保存し、別プロセスで一度だけリンクして
二回呼び出す。最初の呼び出しが `17` を返し、次の呼び出しが `index 2 is missing` を
出力して終了コード 1 で停止する。

```sh
cargo run -q --locked -p yu-core --features syntax --example run_dynamic -- --emit int int > target/require.json <<'EOF'
my require v i = case v:
    opt::just x -> x
    opt::nil -> builtin::abort "index %{i} is missing"
EOF
{
    cat target/require.json
    echo '{"owner":0,"tag":1,"payload":{"Num":"17"},"args":[{"Num":"0"}]}'
    echo '{"owner":0,"tag":0,"payload":null,"args":[{"Num":"2"}]}'
} | cargo run -q --locked -p yu-core --features jit --example run_dynamic -- --run
```

`--emit` には型引数、追加引数の順に、それぞれコンマ区切りの型名を渡す。空の列は
`-` で指定する。`--run` の最初の行は保存したコードで、以降は一行一呼び出しとなる。
`owner` と `tag` は読み込んだ宣言の中での番号であり、異なるモジュールに共通する
永続的な ID ではない。Rust からは `Function::key` で構築子名を解決できる。

[リンク](src/effect/nominal/runtime.rs) の段階でメッセージと戻り値が参照する引数、
入口、コード中の行き先を検査する。呼び出し時は表を一度引き、引数を検査する。
追加引数の個数が一致すれば、型の比較は各位置につき最大一回である。
正常終了する腕は VM または Cranelift の入口を一つ呼ぶ。異常終了する腕は
ホストが診断文を組み立てる。型の合わない外部入力は実行前に拒否する。
[証明範囲](../../lean/Fresh/README.md#実行時に構築子を受け取る関数) を参照。

### 複数の呼び出しから入力型を推論する

[Function::infer](src/effect/nominal/syntax/cases/instances.rs) は同じ関数を使う
呼び出し列と外側の型制約を受け取る。各 `Site` は enum の型引数、追加の引数、結果の
型変数を番号で指定する。同じ番号は呼び出しをまたいで同じ変数を指す。

たとえば `my choose v fallback = case v: nil -> fallback, just x -> x` の
結果を `int` に制約すると、`v` の中身と `fallback` の両方に `int` の上界が伝わる。
[テスト](tests/case_instances.rs) ではこの関数を四か所で使い、整数用と真偽値用の
二つのコードを生成する。入力型の列が同じなら、要求する結果の型が違っても
`routes` から同じ `images` の要素を参照する。

共通の解がなければ全体が型エラーになる。解が得られても、入力型に `any` や `str` が
残った呼び出しは `routes` が `None` となる。型付けの結果は `solution` に残り、
他の呼び出しで生成できたコードはそのまま使える。
[証明範囲](../../lean/Fresh/README.md#呼び出し側の制約から入力型を得る) を参照。

## 命令列を出力する

リポジトリのルートから次を実行する。

```sh
cargo run --locked --quiet -p yu-core --example compile_mono < crates/yu-core/examples/identity.json
```

[入力例](examples/identity.json) は一つの恒等関数を真偽値と整数に適用する。
[compile_mono](examples/compile_mono.rs) は関数群と呼び出し側を標準入力から一組読み、
成功時に [Program.image](../../lean/Fresh/MonoImage.lean) に対応する JSON を標準出力に書く。

```json
{"code":[[17,{"One":{"Ret":"Input"}}]],"entries":[{"BoolBool":17},{"IntInt":17}]}
```

`code` は関数番号と型を消去した本体の組、`entries` は出現順の型付き入口である。
整数リテラルは任意精度の十進文字列で渡す。出力には呼び出し側の式や捕捉した値は含まれない。
Rust で読み戻すときは `Image` にデコードし、`Image::link` の後で各入口を実行できる。
入力を解釈できない場合や型推論が失敗した場合は、命令列を出力せずに異常終了する。

## Cranelift で再帰関数群を実行する

`jit` feature を有効にすると、[Executable::jit](src/mono/jit.rs) が
`Definitions::compile` と `Compiled::link` を経た関数群からネイティブコードを生成する。
返った `JitClient` の `run(depth)` は呼び出し側を Rust で進め、各入口で機械語を呼ぶ。
`Program::jit` は関数群だけを受け取る。[Resolved::export](src/recursive.rs) に
複数の `Entry` を渡すと、全入口で捕捉変数の解を共有したコード表と解が得られる。

[生成処理](src/mono/jit/emit.rs) は各宣言に一つの基本ブロックを置き、
同じ宣言の整数用と真偽値用の入口から同じ本体に入る。末尾呼び出しは直接ジャンプする。
二段の呼び出しに限り、後段の入口と深さを Rust 側の配列に保存する。
入力、定数、減算結果が符号付き 64 ビットを外れたら、その純粋な入口だけを任意精度で再実行する。
コンパイルに失敗した場合はエラーを返し、元のプログラムはそのまま使える。
生成コードのポインタを外へ出さず、実行器を破棄したときにコードのメモリを解放する。

[Lean の実行モデル](../../lean/Fresh/NativeDrive.lean) は任意精度版との一致を示す。
Cranelift の出力は `sh lean/Fresh/check.sh --jit` でソース評価と照合する。
生成した機械語そのものの形式検証、変換時間や実行時間の上限は含まない。

## 関数群の推論

[lower](src/recursive/lower.rs) は関数本体から区間制約、呼び出し辺、未解決の method と
命令の下書きを取り出す。[resolve](src/recursive/resolve.rs) は各回の先頭で
[強連結成分](src/recursive/graph.rs) を依存先から並べる。未解決の呼び出しに到達できる成分は
一般化を保留する。ほかの成分は一度だけ一般化し、同じ成分内の呼び出しでは型変数を共有する。
別の成分のスキームを使うたびに、捕捉した変数を残し、局所変数を新しくする。

各回で未解決の呼び出しを持つ成分ごとに一度、[下界の閉包](src/interval/projection.rs) を作る。
receiver に届いた構築子と method 名で宣言を一つに絞れた箇所だけを、元の順序でまとめて確定する。
新しい辺によって次の回で成分が合流することがある。`Resolved::stats` で探索の回数、
そのために作った閉包数、保存した成分数を取得できる。閉包数には一般化と最終検証を含めない。

## 型変数を共有する role の需要

[Requirements::group](src/method/demand.rs) は一つの可視範囲の需要をまとめる。
`require(r, s)` は `r` から同じ引数の `s` を要求する。元の需要ごとに到達できる role を展開し、
同じ role・同じ引数数の組で各入力位置に共通の型変数があればまとめる。
上界のみに現れる型変数も含む。具体的な項の番号や出力は共有の判定に使わない。
各組の `origins` は入力順、`constraints` は区間の上下限と中心の等式を表す有向辺である。
同名の出力を合わせるのはその role の中だけである。ひとたび `R(a, out = x)` と
`R(a, out = y)` がまとまると、入力に x と y を使う `S(x)` と `S(y)` もまとまる。
同じ SCC の中で分かった等式は、別の role の共有判定にもその場で使う。

[併合](src/method/demand/fusion.rs) では単一入力なら変数ごとに先頭の需要だけを覚える。
入力が複数の場合は位置と変数を共有する需要の対を調べる。
[変数の索引](src/method/demand/fusion/variables.rs) は、変数の等式が増えると、
新たに同じ組になる二つのリストの間だけを照合する。元の変数と出現の合計が小さい側を移す。
一つの入力位置で最終的に同じ組に入る登録が m 件なら、比較するのは最大 m(m−1)/2 対である。
同じ需要が複数の変数を通して登録された場合、それぞれを一件と数える。
[Lean](../../lean/Fresh/RoleDemand.lean) は安定な最小の分割、順序独立性、併合回数、
交差制約、区間から生成する辺の数を扱う。Rust の表操作の実行時間は証明に含まれない。

[Program::compile_with_demands](src/recursive/branch.rs) は単相化前の関数群と
[関数ごとの需要](src/recursive/branch/demands.rs) を受け取る。`Slot::Local(i,j)` は
引数（i = 0）または束縛した値の列 j、`Slot::Result(j)` は関数の戻り値の列 j を指す。
スカラーは列 0、enum の型引数は列 1 以降である。`Slot::Variable(id)` は SCC 内でだけ
共有する補助変数である。入力の型が分かる前に制約を足せる。別の SCC の束縛は参照できない。

[推論](src/recursive/branch/infer.rs) は関数本体の呼び出し関係から SCC を決め、
各 SCC で一度だけ需要をまとめて同じ区間グラフに辺を足す。一般化後は通常の単相な入口を
生成する。需要そのものを命令列に含めない。既存の `Program::compile` は追加の需要を持たない。
[Lean の統合定理](../../lean/Fresh/UnionProgramProof.lean) の `unified` と `demandWork` が
この型判断と伝播回数を扱う。[照合](examples/check_methods/program.rs) は
[RunMethods](../../lean/RunMethods.lean) の結果と各入力型の入口を比較し、保存・復元して実行する。

一般の需要列を渡す側は、併合の外で既知の等式を同じ代表番号に正規化しておく。
任意のソースから需要を抽出し、外部で新たに等式が判明したときに再び解く接続は残る。
整数に解決済みの同じ演算子が左に連なるときは、[命令生成](src/recursive/branch/compile.rs) で
`RoleDemand.project` に対応する簡約を行う。`x + 1 + 1 + 1` の途中の二つの結果用に
型のスロットを作る必要はない。加算命令の数と順序は変わらない。

## effect 行の method

[Scope::resolve](src/method.rs) は SCC 確定時に dot 一つの参照先を決める。
名前、親、宣言は番号で渡す。可視な宣言表は所有者と名前の組ごとに一つの宣言を持つ。
値の型から得た候補を `Some(hits)`、値の型が最後まで未知なら `None` で渡す。
field と型に紐づく method、role、捕捉可能な親の順で探し、候補があった段で決める。
同じ段の異なる候補が二つあれば `Ambiguous` になる。全て空のときは、値の型が未知なら
`RequireField`、既知なら `Missing` を返す。結果の選択に候補一覧の複製は不要である。

- 残余行を直接使うときは、親ごとの [Slot](src/method.rs) を `parents` に渡す。
  現在位置と同じ符号付き座標を持つ出現が一つ以上ある親だけを返す。先に解決した段があれば
  `Scope::resolve` はこのイテレータを読まない。
- 行全体が呼び出し先から伝わる再帰ブロックでは、[Snapshot::finish](src/method/block.rs) に
  各定義の具体的な親、未確定の行変数、呼び出し先、戻りの行注釈を渡す。
  逆向きの辺を作り、各定義と行の要素の組を一度だけ作業リストに載せる。
  呼び出し辺が E 本、異なる行要素が H 個なら、伝播でたどる辺は重複を含めて高々 E × H 本となる。
  これは実装の走査回数の見積もりである。行変数も保存するが、注釈検査と
  `Snapshot::resolve` はこの時点で具体的な親だけを参照する。

再帰中に effect method の選択で辺が増えるときは [feedback::resolve](src/method/feedback.rs) を使う。
[§5.8b](../../spec/05-effects.md) の判定一回ごとに、行の伝播が止まってから
一意な参照をまとめて固定する。選択先の現在の行と後から増える要素を呼び出し元へ渡す。
探索の対象となる producer 自身の行をそのまま転送する場合は、入力の呼び出し辺に明記する。
`answers` は入力の箇所順に固定した選択先を返し、未決の箇所には最終行に対する判定を返す。
`annotations_valid` は全ての辺が加わった後の戻りの行注釈の判定である。

元の辺 E 本、探索箇所 D 個、異なる行要素 H 個に対し、元の辺の伝播は高々 E × H 回、
追加辺は接続時の再送と作業リストからの伝播を合わせて高々 2 × D × H 回、
探索箇所への通知は高々 D × H 回となる。先行する段の探索、表の内部処理、型検査の費用は別である。
これは Rust の処理回数の見積もりであり、Lean の [判定回数の上限](../../lean/Fresh/EffectMethodOrder.lean)
は各回に行を再計算する参照実装についての定理である。

[Definitions::infer_effects](src/recursive/effects.rs) は、全ての dot が effect method に決まる
一引数の関数群で、[Feedback.publish](../../lean/Fresh/EffectMethodScc.lean) に対応する。
宣言順と本体内の出現順に、各 dot の名前に対応する番号、可視な宣言表、値の型から得た候補を
呼び出し側から受け取る。行の制約も入力である。最終的な全ての呼び出しで SCC を一度分割し、
中間変数と選択先の引数・戻り値を合わせて検査する。結果の `solve` でスカラーの署名を照会できる。
先行する段の候補の再推論や role・field 制約の解決、handler の命令生成は含まない。
`Definitions::compile` は引き続き純粋な関数群用である。

## 浅い handler と複数回の再開

[effect::Instr](src/effect.rs) は [Machine.compile](../../lean/Fresh/EffectMachineCompile.lean) で
検査し、操作の親・番号・衛生性の印を確定した命令を受け取る。
[Instr::run](src/effect/vm.rs) の結果が `Suspended` なら、同じ要求に複数回応答できる。

```rust
use yu_core::effect::{Instr, Mark, Outcome, Value};

let key = Mark { parent: 7, op: 4, weight: vec![0] };
let action = Instr::Zero(Box::new(Instr::Send(key, true)));
let Outcome::Suspended(q) = action.run(4) else { panic!("expected request") };
assert!(matches!(q.resume(0, 2), Outcome::Returned(Value::Bit(true))));
assert!(matches!(q.resume(7, 2), Outcome::Returned(Value::Bit(false))));
```

[スタック](src/effect/stack.rs) は handler を置くときに新しい配列を開く。
要求が起きると、実行中の配列をそのまま共有し、配列ごとに先頭の handler を調べる。
印が異なる arm の guard は実行しない。捕捉した arm で使える継続からはその handler を外す。
条件に合わず外側に渡す場合は、元の要求の継続にその handler も残す。
guard が別の操作で中断しても、この二つを区別する。

保存した配列の区間が K 個なら、再開時に K 個の参照と範囲を積む。
フレームを一括複製せず、実行時に取り出すフレームだけを読み出す。
新たな計算は専用の配列に積む。配列への追加は償却定数時間で、
arm の照合、環境の参照、メモリの解放は別に費用がかかる。
区間の一部だけが残っていても、参照がある間は元の配列全体が残る。

この入口では操作の引数は真偽値、応答と整数値は `u64`、印の各成分は `i64` である。
命令の実行に使うステップ数は区間をまとめて飛ばした場合も各フレームを数える。
Rust 側では入力の型や許可を再検査しない。一般の `.yu` からの変換、
`Definitions::compile` との統合、ネイティブコード生成は含まない。

## 関数を返す handler の型推論と実行

[Call::compile](src/effect/call.rs) は解決済みの `f(g(x))` を、関数を生成する式の列
`[f,g]` と引数 `x` として受け取る。内側の `Install` の許可は呼び出し側が与える。
[Instr::infer](src/effect/infer.rs) は guard を含む全ての arm を検査し、
操作 arm には捕捉前の行と値の型を渡す。残った tag には元の payload 全体を残す。
値の集合では整数値の違いを消し、行の集合では親、操作、衛生性の印を区別する。

`Program::summary` で型と行を取得し、`Program::run` で同じ式を実行する。
途中で停止した `Pause` は `resume` で何度でも再開できる。
`Factory::compile` から関数を一つだけ用意する場合は、引数の領域を明示する。
`immediate` は生成時の行、`latent` は呼び出しの値と行である。
`create` が返す関数は入力を検査し、保存した継続と引数から計算を再開する。

```sh
cargo test --locked -p yu-core --test calls
```

[テスト](tests/calls.rs) は関数を作る途中、引数、関数本体での中断を区別する。
[Lean の出力](../../lean/RunCalls.lean) を [check_calls](examples/check_calls.rs) に渡すと、
受理・拒否、受理時の値の集合と行、外部への要求、各応答での再開を比較できる。
検査用の `Install` は全て glob である。外側の許可は個別に入力する。
この経路は Rust の明示スタックで動作する。スカラー用 JIT との統合は含まない。

## 解を一つずつ取り出す

[Search::new](src/effect/logic.rs) は選択と失敗を表す異なる二つの印を受け取る。
`search.start(&code, &runner)` の結果に対し、`msplit()` は一つの解と続き、終了、
または外部への要求と再開関数を返す。時間切れと不正な状態も区別する。
同じ探索を再度分割するとその計算を繰り返すため、次の解には返された続きを使う。

選択の右枝には継続と返答だけを保存する。現在の枝が失敗したときは次の枝を取り出す。
外部へ転送するときは、まだ試していない枝も同じ再開関数に残す。
`Logic` には順序を保つ `append` と `bind`、解を交互に取り出す `interleave` と `fair_bind`、
先頭だけを取る `once`、条件の解を使い直す `ifte` がある。
[使用例とテスト](tests/logic.rs) と [Yulang の記述例](../../lean/Fresh/Logic.md) を参照。

[Runner::plain](src/effect/arm.rs) は操作をそのまま探索へ渡す。
`Arms::compile` は許可を親ごとに調べ、規則の全入口をまとめて型検査する。
`arms.runner(fuel, depth)` または `arms.jit(fuel, depth)` は、
印が一致した最初の規則で純粋な関数を呼び、その結果によって継続への返答を選ぶ。
各 VM 呼び出しに `fuel`、各関数の呼び出しに `depth` を与える。
JIT の対象は純粋な関数群で、継続と探索は Rust が扱う。探索用の二つの印は解決済みとする。

```sh
cargo run --locked --release -p yu-core --features jit --example time_logic
```

[計測例](examples/time_logic.rs) は二択を 13 回重ねた 8192 解を列挙する。
解ごとに同じ関数を呼び、末尾再帰で 0、16、1024 回減算する。
型推論とリンク、JIT 生成、実行を分け、実行順を交互にして各 9 回の中央値を表示する。
VM は任意精度、JIT はこの入力で 64 ビット整数を使う。両者の差には整数表現の影響も含む。

## 呼び出し側の推論と実行

1. `Definitions::compile` は
   [two_pass::resolve](src/mono/two_pass.rs) で呼び出し側を後ろから、次に前から走査する。
   呼び出し先ごとに整数・真偽値の四通りの署名を一度ずつ調べる。各変数に対する後続の要求を
   二ビットで表し、実際の引数の型とその要求を満たす最初の署名を選ぶ。曖昧な箇所が多くても
   関数群が型変数を捕捉しない限り署名列を列挙しない。呼び出し側が外から受け取る値はこの条件に影響しない。
   型変数の捕捉があれば候補の署名列全体を一度検査する。単独で成立する署名を組み合わせた
   候補がなければ、その時点で拒否する。

   候補が共通の割り当てを持たない場合や低水準の `Client::infer` では、
   [predict::select](src/mono/predict.rs) が関数ごとに単独で成立する署名を記録し、
   引数の型や先行する呼び出しの戻り値型から署名列を求める。
   署名が複数残る場合は [search::first](src/mono/search.rs) に出現順の呼び出し先を渡す。
   探索中は捕捉する型変数について共通の割り当てが存在するかを途中で調べ、
   呼び出し側と関数群を一緒に検査して通った最初の署名列と証人を返す。
   [infer::available](src/mono/infer.rs) で単独の署名と探索途中の署名列の可解性を調べる。
   捕捉変数の具体的な割り当てが必要な候補には `infer::solve` を使い、
   [Table::prepare](src/interval/exports.rs) で解を保持する。コード生成時に捕捉型の木は展開しない。
   署名が一つに定まる場合も全体を検査する。
   [Client::infer](src/mono/client.rs) はスカラーの呼び出し側について、捕捉した値、
   式、結果の変数名を受け取り、この探索から署名列、戻り値型、外側の型変数の解を返す。
   加算とゼロ判定のオペランドや、使われない束縛も検査する。
2. [assemble](src/mono/assemble.rs) は型検査後の各関数の命令の下書きと選択計画を受け取る。
   引数の型式には同じ表の識別子を使う。呼び出し元、receiver を作る関数、method 名、
   引数の型式、中間変数が全て一致する最初の選択を使う。
3. [Image::link](src/mono.rs) は疎な関数番号を配列の添字に変換する。
   入口や実行されない枝も含めた参照先の存在を調べ、番号の重複や欠落を拒否する。
   ここでは符号なし 64 ビットの関数番号を用い、配列の位置と評価深さは usize で表す。
4. [Program::run](src/mono/vm.rs) には入口の位置、値、深さを渡す。
   入口は宣言順ではなく呼び出しの出現順に並ぶ。内部は任意精度整数のレジスタを一つ持つ。
   通常の呼び出しは末尾呼び出しであり、連続する二つの呼び出しでは後段の位置と深さだけを保存する。

[Client::compile](src/mono/direct.rs) は型推論と組み立てをまとめて行う。`Compiled::image` で
単相化した命令列と入口を参照できる。`Compiled::link` の後、`Executable::run` は
スカラーの呼び出し側を含むプログラムを実行し、値または深さ切れを返す。局所束縛だけなら深さは不要である。
型検査と実行では同じ変数の探索とスコープの復元を使う。型検査では整数の値を複製しない。

低水準の `Client::compile` を直接使うときは、同じ関数群から得た制約、命令の下書き、選択計画を渡す。異なる関数群の入力を
組み合わせた場合の整合性は検査できず、実行時に `Stuck` となる可能性がある。
呼び出し側の文の列は反復処理する。入れ子の式の処理と型式の読み込みには再帰を使う。

署名と変数の型の記録、組み立て、リンクにハッシュ表を使う。実行ループ内で関数名や型を検索しない。
呼び出し側の record や handler の評価は Lean 側にある。曖昧な署名列の探索や
成分間でのスキームの展開が大きくなることがある。
Rust のソースが Lean のモデルを実装していることの形式証明や実測による性能保証はない。

## 型区間と共有する型変数

[Problem::is_satisfiable](src/interval/decision.rs) は有限木の解が存在するかを判定する。
一般化の前や [Table::is_satisfiable](src/interval/exports.rs) で署名列を調べるときは、
この判定で解の構築を省く。参照する定理は [Pair.exact](../../lean/Fresh/IntervalPairSolver.lean)
と [available_feasible](../../lean/Fresh/IntervalPairQuery.lean) である。

1. 部分型の閉包から共通下界を持つ上界の組を求める。関数の戻り値に現れる組など、
   明示的な下界がない組も扱う。不変フィールドの等式から追加された辺は、登録済みの組と照合する。
   [Direct.exact](../../lean/Fresh/IntervalPairDirect.lean) の前提を満たすときは組の表を省く。
2. [深さの検査](src/interval/decision/depth.rs) では、一つの上界と高々一つの下界を組にし、
   下界の走査を共有する。深さ優先で訪問中の組や行に戻れば拒否する。
   すべての子の上界が基本型、変数、any に限られるときは
   [Kernel.shallow](../../lean/Fresh/IntervalPairShallow.lean) により探索を省く。

部分式数を n とすると、組と行はそれぞれ高々 n(n+1) 個である。
各頂点を一度だけ展開するときの[辺数の上限](../../lean/Fresh/IntervalPairRowCost.lean)は三次式になる。
Rust のハッシュ表や深さ優先探索自体は Lean の証明対象に含まれず、実装は差分テストで照合する。

[Problem::prepare](src/interval/deferred.rs) はすべての制約を検査してから、
解を [Solution](src/interval.rs) として返す。`solution.get(i).view()` で変数 i の外形が得られる。
関数の引数と戻り値には個別の参照があり、それぞれ `view()` を呼んだときだけ子の上下界を集める。
不変フィールドでは明示された子の行から読み直す。変数や辺の順序が異なっても
[従来の解と同じ位置](../../lean/Fresh/IntervalPairPath.lean) を参照する。

読み取り済みの節点は解ごとに記録し、同じ上下界を持つ節点は子の参照を共有する。
複数のスレッドから読む場合も、記録を更新する間は同じロックを使う。参照を返す前にロックを解放する。
保持する情報量は異なる読み取り位置の数に応じて増える。全経路を列挙したときの
費用は[一経路の上限](../../lean/Fresh/IntervalPairPathCost.lean)に含まれない。

[Problem::solve](src/interval.rs) は解をすべて構築して元の制約を再検査する。
部分式を共有して番号を振り、新しい辺を処理する際にその両端に接する辺から推移関係を追加する。
関数の引数では上下を入れ替える。不変のフィールドでは複数の上界に等式を課し、新しい辺があれば再度調べる。
[候補型の構築](src/interval/walk.rs) は [Rigid.Memo](../../lean/Fresh/IntervalMemoSolver.lean) と
同じく、同一の閉包では完成した上下界の組を再利用する。構築中の組に戻ったら有限木の解はない。
例えば `α ≤ box α` はこの時点で拒否し、`box α ≤ α` は `α = any` を許す。
最後に元の不等式を代入後の型で検査する。解の参照には `Solution::get` と `TypeRef::view` を使う。

[子の上下界](src/interval/rows.rs) を集めるとき、同じ行を指す子が複数あっても
片側につき一度だけ読む。異なる行の間で重複した端点も一度だけソートに渡す。
複数の行を集めるときに初めて節点数に比例する作業領域を確保し、その回の走査中は
触れた印だけを消して再利用する。一行だけなら各端点は元から一つずつなので印は使わない。
[Lean の件数の上限](../../lean/Fresh/README.md#上下界を集める費用) は、このように
閉包を参照する計算を対象とする。

[構造型の区間](src/interval.rs) における `int <: rat <: float` は
[IntervalNumeric](../../lean/Fresh/IntervalNumeric.lean) に従う。内部フィールドの番号 0 を
数値のために予約し、ユーザーのフィールド名には 1 以降を割り当てる。
数値の三つの型は同じ鎖の節点を共有する。関数の引数側では順序が反転し、不変な型引数には
一致が必要になる。公開する型やスキームでは内部表現を基本型に戻し、method の候補を
調べるフィールド名にも内部ラベルは含めない。

[Exports::solve](src/interval/exports.rs) は Lean の `Center.compile` に対応する制約を受け取る。
必須の制約には未使用の宣言も含む。偶数の変数番号は外側の型を指し、個々のスキームでは先頭の一枠が
その関数の型になる。奇数の番号は局所変数で、異なる要求ごとに新しくする。
[関数群のスキーム](src/recursive/scheme.rs) は各関数の型を示す等式と成分内で共有する区間表に分かれる。
型変数を捕捉する場合、必須の制約には各成分の表を一度ずつ入れる。捕捉が空なら各成分の一般化が
成功した段階で必須の検査は済んでいる。個々の署名を要求するときだけ、その等式と表を同じ割り当てで読む。
同じ関数に同じ引数型と戻り値型を要求する箇所は、外側の割り当てが共通なので一度だけ調べる。
各問い合わせは独立に解き、途中で得た外側の型を後続の問い合わせに固定しない。

## 検証

リポジトリのルートで `cargo test -p yu-core` を実行すると、探索順、分岐ごとの参照先、
再帰の打ち切り、任意精度整数、入口の型の検査を行う。

`sh lean/Fresh/check.sh --rust` は Lean の検証後に [RunInterval.lean](../../lean/RunInterval.lean) の
不等式に対する受理・拒否と、受理時の各型変数への代入を [check_interval](examples/check_interval.rs)
で照合する。Lean と Rust でそれぞれ判定だけを行う経路と解を構築する経路を比較する。
型変数は入力式から Rust 側でも集め、欠落と重複を検出する。
照合用の JSON では拒否を `null`、変数のない問題の受理を `[]` で表す。
[RunMethods.lean](../../lean/RunMethods.lean) と [check_methods](examples/check_methods.rs) は
role の需要の分割と出典の順序、各親の残存出現から見える親、dot の選択、再帰ブロックの受理と拒否、受理した各定義の
行要素と選択先を照合する。選択先が増える再帰ブロックでは進行回数、各箇所の判定、最終行、注釈の合否を比べる。
[RunHandlers.lean](../../lean/RunHandlers.lean) と [check_handlers](examples/check_handlers.rs) は
値、外に届く要求、各応答で再開した結果を照合する。各段階で必要なステップ数を Lean から渡し、
Rust でも一歩少ない予算なら打ち切ることを調べる。
[RunLogic.lean](../../lean/RunLogic.lean) と [check_logic](examples/check_logic.rs) は、
元の式から集めた全解と、型検査した関数を呼びながら探索を分割した結果を外部要求の各応答で比べる。
`--jit` では同じ 240 件を Cranelift の関数群でも検査する。
続いて [RunMono.lean](../../lean/RunMono.lean) から関数群の定義と制約、呼び出し側の式と捕捉した値、
命令の下書き、選択計画、期待する命令列と実行結果を出力する。
[check_mono](examples/check_mono.rs) は関数群の定義から推論する経路と、Lean の制約と選択計画から
組み立てる経路を別々に検査する。method の順序、署名の絞り込み、探索、拒否、組み立ての結果を Lean と比較し、
各入口を複数の値と深さで実行する。さらに呼び出し側全体を実行し、元のソースの評価と比較する。
値と打ち切りの期待値は消去前の関数本体から求める。小さな例では全候補の局所検査の結果と、
各接頭辞での関数群の制約の可解性も Lean と照合する。16 回の呼び出しを含む例では全候補を列挙しない。
受理した問い合わせとコンパイル結果では、捕捉変数すべての型を両経路で読み出して Lean と比較する。
例えば、同じ恒等関数の整数用と真偽値用の入口を別々に問い合わせると、捕捉した
`box (α → bool)` の引数型が整数と真偽値に変わる。制約のない捕捉変数は両方で `any` となる。
