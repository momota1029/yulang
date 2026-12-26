# 章5 effect と handler

状態の凡例は [README](README.md)。この章は **利用者から見える effect の意味**を書く。
solver の内部表現（directed stack weight、`J = H ∩ Common(L)` による row の分割など）は、仕様ではなく核の計算体系（Lean）の側で扱う。
effect 注釈が位置によって意味を変える点は、先に確定した [T2・T3](traps.md) が本体で、5.5 でまとめる。
素材は effect 行を `;` 区切りで書いていたが、ここでは新表記の `,` に直してある（[T1](traps.md)）。

## 5.1 `act` と operation　〔補完は確定、他は仮採用〕

```yulang
act flip:
    our coin: () -> bool

my bit = flip::coin()
```

- `act` は effect の family を作る。同名の companion module ができ、operation は `flip::coin` のように参照する。
- operation は `our`（または `pub`）の型 signature として並べる。
- **operation の呼び出しは普通の関数呼び出しに見える。** 呼んだ computation の型には、その effect が残る（`flip` が effect 行に入る）。
- operation の signature に出てくる、`act` の型引数ではない型変数（`'b`）は、その operation だけの多相になる（確定, 2026-11-04）。呼び出しごとに別の型で使える。呼び出す側は好きな型を選べる（`apply::twice (\x -> x + 1)` のように）。一方 handler の側では、その `'b` が何の型か分からない抽象的な型として受け取る（`'b -> 'b` の関数らしいが `'b` は不明。確定, 2026-11-04）。呼ぶ側で全称、受ける側で存在のように働く。handler の中では、`'b` の値は型が合う範囲（`k` に渡して再開する、別の `'b -> 'b` と合成する）で流すだけ。`'b` は handler の中に閉じ込められ、handler 全体の結果の型や外側の環境の型に現れてはならない（エラーにする。確定, 2026-11-05。存在型は導入しない）。operation の signature に role の制約を書けば、handler でもその role の method を使える（確定, 2026-11-04）。綴りは署名の下の `where`（確定, 2026-11-05。章6.3）。

- **operation に引数として渡す関数の行**（確定、2026-12-15 のユーザー決定）。
  `our ask: (() -> int) -> int` では純粋な関数を要求する。`() -> [] int` と明記しても同じ。
  `() -> [_] int` や `() -> ['e] int` では、操作の局所的な行を handler の腕で抽象的に受け取る。
  その行は腕の外の型にも計算の行にも出せない。例えば `ask f, k -> k (f())` は
  `f()` の行が外に出るため、送信元が純粋な関数しか渡していなくてもエラーとなる。
  `ask f, k -> k 1` のように受け取るだけならその行は生じない。
  通常の関数の推論と callback の捕捉許可は 5.5 に従う。
- **親の行引数**（確定、2026-12-15 のユーザー決定）。腕の外まで行を伝えるには
  `act observe 'e:` と宣言し、`our ask: (() -> ['e] int) -> int` と書く。
  同じ親の要求は 5.1a に従い一つにまとめ、この位置では行の和を取る。
  例えば `observe '[query, log]` の腕で `f()` を呼ぶと `[query, log]` が生じる。
  受け取るだけならどちらも生じない。

```yulang
act ref_update 'a:
    our get: () -> 'a
    our map: ('b -> 'b) -> ()      // 'b はこの operation だけの多相
    our log: 'b -> ()
        where 'b: Display          // handler でも 'b に Display の method が使える
```

- effect は型引数を持てる: `act ref_update 'a:`。行には `ref_update int` のような entry が入る。
- operation の signature は、最後の戻り位置に effect が書かれていなければ、その `act` の effect を**補う**（確定, 2026-11-04）。
  effect を送出しない operation は作れない。
  戻りに effect を書いたときも、その `act` 自身の effect は自動で足される（確定, 2026-11-04）。`our coin: () -> [io] bool` は `() -> [flip, io] bool` になる。書いた effect は追加であって、置き換えではない。
- **unit を受ける操作名の値**（確定、2026-12-17 の[ユーザー決定](../notes/questions/bare-operation-reference.md)）。
  §3.3 のとおり `()` は一つの引数である。例えば `act ask` の `our get: () -> int` では
  最後の戻り位置に `[ask]` を補い、`ask::get` 自体は `() -> [ask] int` の関数値になる。
  その名前を束縛したり渡したりするだけでは要求は生じない。`ask::get()` で unit を適用したときに要求が生じる。
  `f ask::get` は `f (\() -> ask::get())` と同じラベルと保護を持つ（5.4・5.5）。
- 一般に、関数型の戻り側には形式上いつも effect 行が付く。`'a -> ('b -> 'c)` には形式的に `'a -> [e] ('b -> 'c)` が付く。
  表示で行が見えなくても、型の中には行がある。

出典: `main:web/docs/ja/reference/effects.md`、`main:notes/design/yulang-language-report.md` §5.8

### 5.1a 同じ親コンストラクタの effect をまとめる　〔確定, 2026-12-12〕

行と許可は、親となる `act` の宣言ごとにまとめる。同じ行に `ref_update 'a` と
`ref_update 'b` が現れたら、型変数が未解決の時点から `ref_update` の欄は一つである。
型引数の各位置も一つにまとめる。合流しただけで `'a = 'b` という制約は生じない。

handler は、同じ親の同じ operation で、その位置から見える要求を、型引数によらず一緒に受ける。
型引数が payload に現れるとき、arm は届き得る全ての値を扱う。型引数が応答に現れるとき、
継続へ渡す値は、どの要求の継続にも渡せなければならない。

| 型引数の使われ方 | 二つの要求が `'a` と `'b` を使う場合 |
| --- | --- |
| handler が受け取る値 | `'a \| 'b` を扱う |
| handler が再開時に渡す値 | `'a & 'b` を満たす |

別の operation と、外から持ち込まれ保護された要求は、その arm の捕捉対象に加えない（5.2・5.4）。

出典: 2026-12-12 のユーザー決定（親ごとの行と許可、同じ operation の一括捕捉、受け取りの union と再開の intersection）。

### 5.1b 同じ状態に対する書き込みと読み出し　〔確定, 2026-12-12〕

例として、一つの状態を扱う `state` の型引数を、中心 `'b` を持つ型区間で表す。
書き込む値の型は下界を、読み出し側が要求する型は上界を与える。
次の表記は各操作が行の型引数に加える情報を示す。

```text
put で 'a を書く     state('a | 'b & any)     'a ≤ 'b
get で 'c を求める   state(never | 'b & 'c)   'b ≤ 'c
同じ状態で両方使う   state('a | 'b & 'c)      'a ≤ 'b ≤ 'c
```

書き込みだけでは上界が、読み出しだけでは下界が増えない。複数の書き込みは下側で
union を取り、複数の読み出しは上側で intersection を取る。中心は全ての操作で共有する。
例えば `put` と `get` がどちらも `'a` を指定すれば、`'a ≤ 'b ≤ 'a` から `'b = 'a` になる。
同じ行に現れるだけでは、二つの arm が一つの状態を共有するとは決まらない（5.1a）。

出典: 2026-12-12 のユーザー決定（`state` の `put`、`get` の型区間）、[章6.5 の型区間の表記](06-roles.md#L436)。

### 5.1c 標準出力の捕捉　〔仮採用、Yulang2 互換〕

標準ライブラリの `host act out` は `write: str -> ()` を宣言する。
`print`、`println`、`say` からの書き込みも `out::write` の要求となり、
呼び出す関数の行に `out` が現れる。例えば `our log x = say x` の型は
`'a -> [out] () where 'a: Display` となる。

書き込みを捕捉できるかどうかは 5.2–5.5 の規則で決まる。捕捉した要求の
文字列はその腕にだけ渡る。外まで転送された要求ごとに、実行環境がその
文字列を一度書き出して `()` で再開する。利用者が同名の `act out` を
宣言しても、実行環境が扱うのは標準ライブラリで宣言した操作に限る。

出典は `yulang2-oracle:lib/std/io/console.yu`、[標準の宣言](../lib/std/io/console.yu)、
[Yulang2 と 0.2.0-preview の捕捉例の照合](../web/playground/scripts/originals.mjs)。

## 5.2 `catch`（handler）　〔仮採用〕

```yulang
our all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]
```

- `catch expr:` は handler。operation arm は operation の引数と継続 `k` を受け取る。value arm `v -> ...` は通常終了を処理する。
- `k value` を呼ぶと、operation の発生地点に値を返して元の計算を続ける。`k` は限定継続で、何回でも呼べる（multi-shot。確定, 2026-11-04）。（上の例は `true` と `false` の両方で再開する）。
- value arm は省略できる（確定, 2026-11-04）。省略したら `v -> v` と同じで、`action` の値がそのまま返る。型は handler の返り値の型と合わなければならない。
- 推論される型:

```text
all_paths : 'a [flip, 'b] -> ['b] list 'a
```

  `flip` だけを処理し、残りの行 `'b` は外側へ残す。
- handler は処理できる effect だけを行から取り除く。それ以外は外側へ**伝播**する。
- **operation の payload pattern が非網羅でもよい**（確定, 2026-11-06。「引けるけど引かない」）。arm の payload pattern に合わない要求は、元の継続と一緒に外側へ渡される。その operation は**行から引かれない**（残余に残る）。operation の payload 全体を覆う arm（反駁不能な pattern。guard 付き arm は数えない）があるときに限り、その operation key を行から引く。
  `case` が網羅性をエラーにするのとは違い、`catch` の arm は「引ける範囲のうち、引くものだけ書く」形である。引けない effect の arm を書くのはエラーのまま（5.5）。

```yulang
catch action:
    ask::choose true, k -> k 1     // payload が true の要求だけ処理する
    v -> v
// ask::choose false は外へ渡る。ask::choose は行に残る
```


出典: `main:web/docs/ja/reference/effects.md`、`main:web/docs/ja/reference/control-flow.md`

## 5.3 handler は shallow　〔確定〕

`k` で再開した計算は、**同じ handler に自動では包まれない**（言語として約束する, 確定, 2026-11-04）。再開後に同じ effect が起きても、handler は二度目には発火せず、effect は外側へ伝わる。
続けて受けたいときは、arm の中で継続を handler で包み直す。

```yulang
our run_console(action: [console] 'a): 'a = catch action:
    console::read(), k -> run_console (k "42")       // 巻き直す
    console::println _, k -> run_console (k ())
    v -> v
```

出典: `main:web/docs/ja/reference/effects.md` §handler は shallow

## 5.4 handler hygiene　〔確定〕

handler は、**自分から見える effect は処理してよいが、外側の呼び出し元が持ち込んだ effect を奪ってはいけない**。

```yulang
pub act sub 'a:
    pub return: 'a -> never
    pub sub(x: [_] 'a): 'a = catch x:
        return a, _ -> a
        a -> a

our g h = sub::sub:
    h 0
    sub::return 1

sub::sub:
    g \i -> sub::return i
    sub::return 2
```

この結果は `0`。callback の中の `sub::return i` は外側の `sub::sub` の effect で、`g` の内側に隠れた同じ family の handler が捕まえてはいけない。

- 高階関数 `compose f g x = f(g x)` でも、`g x` が起こす effect を `f` の内側の handler が偶然捕まえてはいけない。
- 呼び出し元が持ち込んだ computation（関数、thunk、data の中の effectful な関数）の effect は、既定では内側の handler から**見えない**。
- 見せたいときは、注釈でそう宣言する（5.5）。
- `enum` の構成子や `struct` の関数 field に明記した行も、その値を渡す境界での許可になる（確定、2026-12-16 のユーザー決定）。
  例えば `enum task = defer (() -> [ask] int)` の値を受け取った関数は、取り出した関数の呼び出しで可視の `ask` を捕捉できる。
  先に別の境界で保護された要求は、そのまま保護される。行変数に入った残りの親まで許可することはない。
- 型変数の具体化で引数が関数と判明した場合も、その引数を渡した境界で保護する（確定、2026-12-17 のユーザー決定）。
  `apply f x = f x` と `expose (h: _ -> [_] _) = …` では、`apply expose cb` の `cb` は
  `apply` の引数 `x` として保護される。`expose` の `[_]` はこの保護を解除しない。
  `apply f (x: _ -> [_] _) = f x` と書けば、`apply` では保護を加えない。
  `id x = x` のとき、`(id expose) cb` は `id` が返ってから `cb` を渡すので、`cb` は `id` の境界を通らない。

```yulang
our compose(f, g: _ -> [_] _, x: [_] _) = f g(x)     // g(x) の表層の effect を f に見せる
```

出典: `main:web/docs/ja/reference/effects.md` §handler hygiene、`main:web/docs/ja/reference/type-theory.md`

## 5.5 effect 注釈の意味（T2・T3 のまとめ）　〔確定〕

effect 注釈は、公開される型の行を説明すると同時に、**高階の境界で handler に何を見せてよいか**を決める局所的な契約になる。
注釈は閉じた形式で書くが、実際には開いた注釈として扱われる（T3）。

**一つの規則として読む**（ユーザーの説明, 2026-11-07。以下の表の内容は変えず、読み方だけを与える）:
高階関数は自由に書ける。そのうえで、**明示的に見える effect は検査される**。
注釈は、どこまでを見える側に出すかの境界の宣言であり、検査されるのはその境界の内側だけである。注釈の無い所は検査されず、推論に任される。
callback の effect が既定で handler から守られる（衛生性。5.4）のも、注釈で見せたものだけが `catch` の対象になる（反変）のも、
戻り値側で本体に具体的に見えている effect だけを検査する（共変）のも、この一つの規則の適用である。

| 位置 | 書き方 | 意味 |
| --- | --- | --- |
| 反変（引数の computation など） | `[console]` | その effect を**引いてよい**行（T2）。許可であって義務ではない |
| 共変（戻り値側など） | `[console]` | 今は具体的な型が見えない行を許す。具体的に見える effect が `console` に収まらなければエラー（T3） |
| 共変 | 省略 / `[_]` | 追加の検査をしない。行は開いたまま |
| 反変・高階の callback | 注釈なし | callback 由来の effect は handler から守られる（空の可視性） |
| 反変・高階の callback | `[_]` | **全部**引いてよい（glob。`[io, undet, console, ...]` と書いたのと同じ。`g: _ -> [_] _` の形） |

- 本体を持たない `role` の method 署名（[§6.1](06-roles.md)、2026-12-15 のユーザー決定）と、`struct` の関数 field の署名（[§4.6](04-types.md)、2026-12-16 のユーザー決定）では、戻り行の省略は純粋を表す。本体のある通常の関数は上の表に従って行を推論する。
- 高階の callback 境界では、**注釈なしは「何も取らない」**。
- **`[console]` のように列挙した注釈は、列挙した effect だけを引いてよい**（T2）。
- **`[_]` は glob** で、**すべての effect を列挙したのと同じ意味**になる（`[io, undet, console, ...]`）。
  `*` でもよかったが、面倒なので通常の hole と同じ `_` で書く（確定, 2026-11-04）。
  effect 行の中の `_` は、型の穴（章4.2）ではなく glob として働く。
- 計算引数を直接 `catch a` するとき、引数の許可にない effect の腕を書くと**エラー**になる。
  `io` を引くには、例えば `f(a: [io] _)` と書く（T2、確定, 2026-11-06）。
- `catch f()` のように式を評価する場合は、その中の callback に腕の親が許可されていなくても
  腕を書ける。腕を置くこと自体には保護を解除する効果がない。保護された要求はその腕を
  通過して外側へ伝わり、戻り行に残る（確定, 2026-12-14）。

```yulang
my inner f = catch f(): ask::get(), k -> k 1
my exposed (f: () -> [ask] int) = catch f(): ask::get(), k -> k 1
my invalid (a: [log] _) = catch a: ask::get(), k -> k 1
```

`inner` は受理され、呼び出し元が持ち込んだ `get` を外側に渡す。
`exposed` ではその位置で可視の `get` を捕まえられる。`invalid` は計算引数 `a` を
直接捕捉するため、`ask` の許可がなく静的エラーになる。

出典: 2026-12-14 のユーザー決定（計算引数の直接の捕捉と `catch f()` の区別）。

### 関数引数の潜在行の残余　〔確定, 2026-12-26〕

関数を引数として渡すと、受け取った側はその関数の潜在行を親単位で扱う。
入力にある親を結果の行から捕捉によって消せるのは、その親の宣言した全操作が
結果に至るどの経路でも捕捉されるときだけである。各操作の網羅性は 5.2、
再開は 5.3、保護は 5.4 に従う。許可しただけでは入力に親を加えない。

例えば `box` に `get` と `peek` があり、`read() = box::get()` とする。
`f: () -> [box] _` に `read` を渡して `f()` を捕捉するとき、`get` だけを
扱う関数でも `peek` だけを扱う関数でも、結果の行に `[box]` が残る。
実行時の要求は `get` 一つであり、対応する腕だけがこれを受け取る。
直接の `catch box::get()` や計算引数そのものの残余は引き続き操作ごとに求める。

出典: 2026-12-26 のユーザー決定（`siblings.yu` の `hit` と `miss`、関数引数の親単位の扱い）。

### 条件式が返す handler の許可　〔確定, 2026-12-14〕

`h c = if c: ha else: hb` の結果に計算引数を渡すとき、実行時には
`c` で選んだ handler の許可を使う。`ha` の許可が `[a]`、`hb` の許可が
`[b]` のとき、`h false (b::get())` では `hb` の腕からこの要求が見える。
腕の順序を入れ替えても、選んだ handler が同じなら捕捉先は変わらない。

静的には[すべての経路での残余を合わせる](07-display.md)。
`h c (if d: a::get() else: b::get())` の行に `[a, b]` が残ることと、
実行時に `hb` が `b::get()` を捕捉することは両立する。

出典は 2026-12-14 のユーザー決定（実行時の許可と Yulang2 との相違）。

普通の関数と handler を選ぶ場合も同様に扱う。例えば `id x = x`、
`h {on=true} = if on: ha else: id` とする。`h(a::get(), on=choose())` では、
先頭の位置引数は計算のまま保留する。`choose()` の結果で関数が決まると、
`ha` はその内側で計算を実行し、`id` は通常どおり引数を評価する。
結果の行には `id` を通る経路があるため `a` が残る。

出典は 2026-12-14 のユーザー決定（普通の関数と handler の選択、後続の名前付き引数）。

### 5.5b 共変の注釈を検査する時点　〔確定, 2026-11-05〕

共変位置の注釈（T3）が「見えている具体 effect」を検査する時点は、**その binding（相互再帰なら SCC 全体）の推論が終わった時点、一般化の直前**である。ソースで注釈を見た順や、本体の中の順序には依らない。

- 戻り値の注釈は本体より前に書くが、本体が起こす具体 effect も見える（`my f(g): [io] _ = undet::choice [1, 2]` はエラー）。
- 引数の注釈から分かっている effect（`g: _ -> [undet] _`）も見える。
- 相互再帰では、同じ SCC の他の member の effect も見える。書く順番を入れ替えても結果は同じ。
- 呼び出し側で、一般化された変数に後から入る effect は見ない。それは型の具体化（代入）であって、注釈の再検査ではない（T3）。
- 入れ子の `my` は、その `my` 自身の推論が終わった時点で自分の注釈を検査し、外側の binding の終わりを待たない。

出典: `main:web/docs/ja/reference/type-theory.md` §effect 注釈の意味の表、[traps.md](traps.md) の T2・T3

### 5.5c 引数の行は「あらゆる行」を許し、関数は引数の効果を起動時に放出する　〔考え方は確定, 2026-11-08, ユーザーの説明。細部は要確認〕

- **`'a -> ['e] 'b` は、`'a ['f] -> ['e, 'f] 'b` に cast できる**（確定, 2026-11-08, ユーザーの説明。旧世代 Yulang2 の実装にある規則）。引数の型に行を書かない `'a` は、「空の行 `[]`」ではなく、**あらゆる行を許す**（全能）。引数に効果のある計算を渡してよく、その効果 `'f` は、戻り値の行に加わる。
- 実際には、関数が**起動されるときに**、引数の計算の効果を放出しているだけである（確定, 2026-11-08, ユーザーの説明）。引数が効果を持つ計算でも、関数を呼ぶ時点でその効果が起き、結果の行に `'f` として現れる。
- この規則は、普通の関数 `'a -> ['e] 'b` を、効果のある引数が来る場所（高階の引数、パイプ `|` の左辺など）に、そのまま使えるようにする。`x | f` で左辺が効果のある計算でも、`f` が値を受け取る普通の関数なら、左辺の効果は起動時に放出され、結果の行に加わる（章3.9）。
- **形式化の位置**（確定, 2026-11-08, ユーザーの決定）: この変換は、**矢印の部分型の規則には入れず**、型が求められたときに入る**明示的な変換（cast）の判断**として扱う。矢印の順序（引数の行は反変、戻りの行は共変）は標準のまま保つ。変換の意味は、引数の計算の効果を、関数の起動時に放出するだけ（実行時の細工はない）。Lean の核では、独立な変換の判断として置き、起動時の効果の伝播と意味の保存を証明する。旧世代 Yulang2 は、構造的な部分型の処理（`crates/infer` の `propagate.rs`）の中の特例として実現しているが、新しい仕様では部分型に混ぜない。
- **変換は、型が求められたときに自動で入る**（確定, 2026-11-09, ユーザー）: 注釈の有無によらない。高階の関数が `int [ping] -> [ping] int` を求め、普通の関数 `int -> int` が渡されたとき、この変換が入る（`labeled` の cast と同じ、需要駆動の流儀）。注釈が変換後の矢印を書いている場合に限る、という制限はない。ユーザーの `cast` 宣言との優先順位は、`labeled` の cast と同じ扱いにする。Yulang2 の「check は通るが run が失敗する」食い違いは持ち込まない。
- 章5.4 の `x: [_] _` は計算のまま `g` に渡す。型の表示では `x` と `g` の入力に同じ行変数を出す（[章7.3](07-display.md)、確定、2026-12-14 のユーザー決定）。
- 要確認: 上記以外での引数行の省略とこの cast の関係、`cast` 宣言の仕組み（6.5）との関係、変換が入る位置（高階の期待型、パイプ `|` の左辺）の細部。

## 5.6 effect family の copy　〔可視性の規則は確定、細部は仮採用〕

```yulang
act original:
    our tick: () -> never

act local = original with:
    our label = "local"
```

- `act copy = source` は alias ではなく、**新しい effect family** を作る。`local::tick` は `original::tick` の別名ではない。
- source から継承するのは `pub` / `our` だけ。source の `my` は copy 先の公開面にも `with:` にも**現れない**。
- source の `our` member が source の `my` の helper に依存している場合、**helper も copy の private として一緒に持っていく**（確定, 2026-11-04）。
  copy 先でも member は動き、helper は外から見えないまま。source の実装詳細を変えても copy が壊れない。

```yulang
act source:
    my helper = 10
    our tick: () -> never
    our twice = helper * 2

act copy = source          // twice は copy でも動く。helper は copy の private
```

- main の素材は「依存すると copy 先で解決できなくなる（ill-formed）。意図した規則」と書いていたが、この章では採らない。
- private の helper が source の operation を呼んでいるときは、copy 先では **copy の operation** を呼ぶように付け替える（確定, 2026-11-04）。
  copy は新しい family なので、source の operation を呼び続けると、copy を handle しても helper が起こす effect が handler に届かない。

```yulang
act source:
    my helper () = tick ()
    our tick: () -> never
    our twice () = helper ()

act copy = source          // copy::twice の中の tick は copy::tick
```

出典: `main:web/docs/ja/reference/effects.md` §effect family の copy、`main:spec/2026-06-25-act-copy.md`

## 5.7 `error` 宣言　〔固定する仕様〕

```yulang
error path_err:
    not_found path
    denied path
```

- `error` は `enum`、throw する operation を持つ `act`、`impl Throw`、`impl Display`、`wrap` helper をまとめて作る短縮形。`from` 付きの宣言には `up` も作る。
  **何を作るかは言語の仕様として固定する**（確定, 2026-11-04）。標準ライブラリの実装詳細ではない。
- **variant は値の constructor と effect の operation の両方**になる。期待型が error なら値、effect の位置なら operation。
- 型注釈のない値束縛の右辺が variant の構築なら、値を優先する。`my e = E::empty` は値を束縛し、`my e = E::item x` では引数 `x` の計算の effect だけが生じる。投げる場合は `fail E::empty` と書く。`E::wrap: E::empty` のような effect の位置では従来どおり operation とする。〔確定、2026-12-15 のユーザー決定、`main:tests/yulang/regressions/runtime/error_display.yu`〕
- **`wrap` は、error effect を handle して `result` に戻す**helper（確定, 2026-11-06）。**`up` は、error effect を別の error effect へ cast する**helper で、`from` 付きの宣言にだけ作られる。型は次のとおり（確定, 2026-11-06）。`path_err::wrap : [path_err] 'a -> result 'a path_err`、`app_err::up : [path_err] 'a -> [app_err] 'a`（`app_err` が `path from path_err` を持つとき。`path_err` の operation を handle して `app_err::path e` として投げ直す。継続は再開しない）。`from` 付きの宣言の `app_err::wrap` は、`from` で結んだ狭いエラーも同時に handle し、`err (app_err::path e)` のように包んで `result` に入れる。
- record payload も許す（章4.5）。

出典: `main:web/docs/ja/reference/effects.md` §error 宣言、`main:web/docs/ja/guide/pitfalls.md`

## 5.8 effect 行の method　〔曖昧時の扱いは確定、他は仮採用〕

```yulang
use std::control::nondet::*
(each [1, 2, 3]).list
```

- `.list` / `.once` / `.logic` のような method は、receiver の型ではなく**effect 行**から選ばれる。
- 同じ行の複数の effect が同名の method を持つと、行が絞られるまで selection は曖昧になる。
- `x.method` の探索は階層ごとに行い、前の階層（field/`with:` の method → role の method → effect 行）で見つかったものが勝つ（確定, 2026-11-04）。後ろの階層は前で見つからなかったときだけ調べる。同じ階層に複数の候補があれば曖昧エラー。
- 推論が終わっても曖昧なままなら、**曖昧エラー**（確定, 2026-11-04）。`impl` の候補が複数あるとき（章6.2）と同じ扱いで、
  利用者が `p::run e` のように path で指定して直す。行の中の順序で選ぶことはしない（行は集合として扱う）。

### 5.8a 探索する親と優先順位　〔確定, 2026-12-13〕

その位置で捕捉できる出現だけを数える。呼び出し元から持ち込まれて保護された出現は候補にならない。
同じ親の operation や型引数が複数あっても、同じ method の候補は一つである。
ある親の出現を全て処理した後には、その親は残余行からの探索候補に入らない。

**union の一部だけに同名の field がある場合**（確定、2026-12-14、ユーザーの設計判断）。受け手の全ての型に field があれば従来どおり field を優先する。一部にだけ field があり、捕捉できる親に同名の effect method があれば、曖昧エラーにする。例えば `[p] (int | {stop: int})` の `.stop` で `p::stop` が使えるとき、実行時の値を見て field と method を切り替えてはならない。handler を使うなら `p::stop` を明示する。

例えば `p` と `q` がともに `.run` を持ち、先に調べる段で候補がなかったとする。
`q` の出現だけが保護されていれば `p` の method を選ぶ。両方が捕捉可能なまま確定すれば曖昧エラーとなる。
値の型が SCC の確定時にも未知なら、role、effect 行、record の field 制約の順に調べる（章6.4）。

出典: 2026-12-13 のユーザー決定（捕捉できる出現のみを探索、値の型が未知のときの優先順位）、章5.1a・5.4。

### 5.8b 再帰を通じて候補が増えるとき　〔確定, 2026-12-13〕

まだ選んでいない method への呼び出しを仮定して、その method 自身の候補を作ってはならない。
現在の呼び出し辺で行が安定した時点を一回の判定の区切りとする。
同じ回の判定では、未解決の各箇所が同じ時点の情報を使う。
章6.4 の優先順位で effect の段まで来て親が一つに決まった箇所をすべて固定し、
選んだ呼び出しをまとめて加えてから、残りの箇所を再び調べる。
新たに決められる箇所がなくなるまで、候補なしによる field 制約への移行は保留する。

- `e.run` の判定時に `p` だけが候補なら、`p::run` の選択によって再帰的に `q` も届いても選択は変わらない。
  同じ回に別の箇所で選んだ呼び出しが `q` をもたらす場合も同様である。
- その回の行が安定したときに既に `p` と `q` が候補なら、伝播の途中で先着した方を選んではならない。
- どの箇所も選ばずには `p` が届かない循環だけでは `p` は候補にならない。残った箇所には章6.4 を適用する。

選択を固定しても、選んだ呼び出しの型制約や effect は検査する。
一般化直前の行注釈の検査（章5.5）には、後から届いた `q` も含める。

出典: 2026-12-13 のユーザー決定（最初の一意な選択を固定、自己正当化を除外、処理順に依存しない判定を優先）、章5.5・6.4。

## 5.9 junction（effectful な条件）　〔確定, 2026-11-06〕

Raku の junction を effect で再現したもの。`any` / `all` は、要素を非決定的に選ぶ値になり、条件が「どれか」「すべて」を表せる。実装は標準ライブラリ（`std::control::junction`）にあり、`if` の条件、`case` / `catch` の guard、prefix の `not` のオペランド、中置の `and` / `or` の各オペランドで使う。

```yulang
if all [1, 2, 3] < any [2, 3, 4]:
    1
else:
    0
```

- `junction` は `act` で、operation として `or: () -> bool` と `and: () -> bool` を持つ。`any xs` は各要素について `or()` を呼び、真の枝でその要素を値として返す。要素がなければ全体が偽。`all xs` は `and()` で同様に、要素がなければ全体が真。
- **`if` の条件が effectful（effect 行に `junction` を持つ）のとき、条件は `junction::junction` で包まれる**（確定, 2026-11-06）。条件が pure なら、普通の `bool` として扱う。包む処理は型に依存して挿入される（章6の辞書や cast と同じ elaboration）。
- 中置の `a and b` と `a or b` は、左辺・右辺をそれぞれ独立した条件として扱う（確定, 2026-12-13）。まず左辺の `junction` を処理する。`and` は左辺が偽なら偽、`or` は左辺が真なら真を返す。それ以外の場合に限って右辺を評価し、右辺の `junction` を処理する。左辺の継続に右辺の評価は含まれない。たとえば左辺が `any []` によって偽を返しても、`or` なら右辺へ進む。
- 標準の prefix 演算子 `not` も条件の境界になる（確定, 2026-12-13）。オペランドの `junction` を処理してから結果の真偽を反転する。このため `not (a and b)` と `(not a) or (not b)`、`not (a or b)` と `(not a) and (not b)` では、それぞれ真偽と右辺を評価する条件が一致する。
- `case` と `catch` の各 guard は、`if` の条件と同じく、捕捉可能な標準の `junction` を処理する（確定, 2026-12-15 のユーザー決定）。`catch` の通常終了と operation の両方の腕に適用する。パターンが合ったときだけ guard を評価し、真偽が確定してから本体か次の腕に進む。照合対象、パターンの既定値、腕の本体、後続の腕はその guard の継続に含めない。guard が偽で `catch` の operation に合う腕が尽きた場合は §5.2 の転送に従う。保護された出現は §5.4 に従い残す。
- 標準の比較演算子はオペランドの `junction` を外へ渡す（確定, 2026-12-13）。比較の結果をさらに加工する式も継続に含まれる。`if` の条件、`case` / `catch` の guard、`not` のオペランド、`and` / `or` の各辺、または明示した handler が処理の境界になる。
- `junction::junction` は handler で、条件の真偽を次のように決める。継続は何度でも呼ぶ（multi-shot）。
  - `or()`: 継続に `true` を渡して全体が真ならそれ。そうでなければ `false` を渡す。
  - `and()`: 継続に `true` を渡して全体が真なら、`false` も試す。そうでなければ偽。
  - `ret b`: 全体の真偽を `b` に決めて抜ける。

```yulang
if all [1, 2, 3] < any [2, 3, 4]: 1 else: 0
// 左の全要素について、右のどれかより小さい → 1
```

- これらは普通の effect と handler の組み合わせであり、`junction` を handle する自前の handler も書ける。
- 出典: `main:lib/std/control/junction.yu`、`main:examples/07_junction.yu`、`main:docs/language/overview.ja.md`「effectful condition」、2026-12-13 のユーザー決定（`and` / `or` の各辺を独立に処理し、右辺は短絡しないときだけ評価。比較は要求を外へ渡す。prefix の `not` は処理してから反転する）、[章1 の `lazy infix`](01-lexical.md#L119)。

## 確認してほしい点

なし（N1 は I8 で解決）。
