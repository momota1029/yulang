# 統合中の型推論の検証範囲

2026-12-15 · 実装・テスト・計測 `8f72de3bf`、Lean と監査 `a36044ea7`。[核の定義と健全性の目標](../../design/2026-12-15-unified-inference.md)、
[610入力の比較と推論時間](timing.md)。

## 構成子の合流と標準ライブラリ

- [合流](../../../crates/yu-core/tests/script_rows/joins.rs)では、使う位置から
  届く上界と各腕が供給する下界を区別した。`if b: just x else: x` は
  `bool -> 'a -> ('a | opt 'a)`。後から `just 1` を渡すと `opt (int | opt int)`。
  分岐の入れ替え、結果への要求、操作に閉じた変数の脱出も検査した。
  再帰辺を独立の下界と数えた実験では `nondet::once` の表示が正しくても
  Lean に渡す証拠が欠けた。合流をまたいで共通の構成子を伝播して修正した。
- [result](../../../lib/std/data/result.yu) の `and_then r f` は
  `result 'a 'b -> ('a -> ['e] 'c) -> ['e] ('c | result never 'b)`。
  コールバックが `ok (query::get())` を返すと `result any 'a -> [query] result int 'a`。
  [標準 enum のメソッド](../../../crates/yu-core/tests/script_modules.rs)
  は宣言の識別子からスキームを開く。[ローカル構造体のメソッド](../../../crates/yu-core/tests/script_rows/exports.rs)
  は直接の関数参照と同じ依存関係に加える。関数を経由して再帰する場合にも行が残る。
- [bytes と path](../../../crates/yu-core/tests/script_text.rs) は
  モジュールを含む宣言名を保ち、非公開のデータを呼出し側に公開しない。
  標準モジュールの推論時も prelude が開く比較・算術・Fold を使い、
  利用者の追加 import はキャッシュに含めない。`bytes::eq` は `list int` の
  要素列の比較を使う。UTF-8 の文字列と連結で同じバイト列を作った結果は真、
  順序を入れ替えた結果は偽。`concat` に `[1]` を渡す未使用の関数は、ドットでも
  修飾名でも `InconsistentTypes` になる。可変変数を含む元のループ一般の推論は未対応。

## 遅延演算子と操作の引数

[標準の表明](../../../lib/std/testing.yu)は Y2 の `main:lib/std/testing.yu` と
同じ四つの関数を `assertion::assert_eq` に渡す。両辺の式を遅延させ、
比較と表示はそれぞれ `.eq`、`.debug` を使う。単項の `assert` は操作の
呼出しをラムダで包んだ。演算子の右辺は宣言したモジュールの中で読み、
各被演算子の値と行は呼出し元で生成する。
[テスト](../../../crates/yu-core/tests/script_lazy.rs)では別名の
`defer` と `first` も定義し、宣言の引数の使い方が推論と実行に反映される
ことを確かめた。標準の `and` と `or` には従来の条件境界の処理が残る。

- `pub check_same(left: 'a, right: 'a) = left assert_eq right` は
  `'a -> 'a -> [assertion] () where 'a: Eq, 'a: Debug`。
  [部分注釈](../../../crates/yu-core/tests/script_partial_annotations.rs)では
  同一の引数列で型変数を共有し、具体化ごとに開き直す。
- 通常の最外の処理は両辺を評価しない。テスト実行は左、右の順に一度ずつ評価し、
  不一致のときに両方の値を表示する。明示した内側の可視な腕があれば先に届く。
  通常実行でも `assert missing`、`assert 1`、`1 assert_eq true` は拒否する。
- [操作の callback](../../../crates/yu-core/tests/script_operation_callbacks.rs)
  では送信ごとに局所型変数を作り、腕ではその型を任意に選べないようにする。
  `ask: (() -> [_] int) -> int` の関数を腕で呼んでその行を外に出すと、
  送信元が純粋でも拒否する。返した関数、積、別の操作の親の行引数への
  脱出も検査した。純粋な関数を要求する `() -> int` と `() -> [] int` は同じ。
  一般化した送信関数でも、後の呼出しで効果のある関数を渡すと拒否する。
- `act observe 'e` の `ask: (() -> ['e] int) -> int` は親で行を共有する。
  `send` が `query` と `log` の一方を使う関数を送ると、
  `bool -> [observe '[log, query]] int` になる（§7.4b の名前順）。
  `handle` の型は `'a [observe 'e, 'r] -> ['e, 'r] ('a | int)`。
  適用した腕のある `check` は `bool -> [log, query] int`、引数を捨てると
  `bool -> int` になる。実行時には選んだ方の要求だけが発生する。
  異なる操作で親の同じ行引数を共有する例と、操作の引数の中で次の操作を
  呼ぶ例も検査した。親に行引数が一つあれば、捕捉許可は `[observe _]` と書く。
- 単純な自己参照は `[observe 'e] as 'e`、行引数内で閉じる例は
  `[observe([observe 'e, query] as 'e)]` と表示する。
  複数の行が互いに再帰するときの表記は §7.3b で未決。
- 親の値型引数を callback 内部に書く場合、callback 内の型変数と応答との共有、
  任意の構造型を含む関数の処理は未対応。全ての再帰・継続の経路について
  行の近似が最小であることは検証していない。

## 演算の要求と辞書の前提

[§6 末尾の決定](../../../spec/06-roles.md) に従って、未使用の関数の演算の要求を残し、
具体的な使用箇所で辞書を選ぶ。610件の中にはこの決定で既知の公開型が変わる例が
なかったため、別に両版の最適化済み CLI で次の定義を `check --types -` に渡した。
`p` の行だけは `our times x y = x*y` も先に宣言した。

| `our` に続く定義 | `301c0cfdf` | `dfde69286` |
|---|---|---|
| `inc x=x+1` | `('a & float) -> ('a \| int)` | `'a -> ('a \| int) where ('a \| int): Add` |
| `half x=x/2` | `('a & float) -> ('a \| rat)` | `'a -> 'b where ('a \| int): Div(out = 'b)` |
| `p=times 3` | `('_a & float) -> ('_a \| int)` | `'a -> ('a \| int) where ('a \| int): Mul` |
| `bad ()=true+1` | `InconsistentTypes` | `() -> ('a \| int \| bool) where ('a \| int \| bool): Add` |

[演算](../../../crates/yu-core/tests/script_rows/arithmetic.rs) では
`mixed x = (x+1, x+1.0, x)` の二つの `Add` が同じ辞書を使う。
`mixed 3` の実行結果は `(4.0, 4.0, 3)`。除算、補助関数、再帰、積の下界も検査した。
既存の演算・Fold・継続の型や拒否位置に関する期待値は、決定と衝突した箇所だけを
更新した。未解決の具体的な呼び出しや不適合な戻り値の注釈は拒否する。
任意の利用者定義の数値辞書、分割した引数や高階の呼び出しを通る全ての演算に
ついて、推論と命令生成の一致を検証したわけではない。

[辞書の前提](../../../crates/yu-core/tests/script_rows/prerequisites/inferred.rs)
では子の値と行を `float` と `[ask]` で制約する。子の `int` と空行はこれを満たし、
親の返り値が `float` なら `42.0`、出力変数をそのまま使えば `42` を得る。
補助関数の仮の型は前提確定後に持ち越さない。三重の辞書、呼び出しの循環と
行の上界も検査した。推論した前提を伝播する対象は、構造体の型引数を受け手とし、
もう一方の入力が基本型または別の型引数になる二入力の辞書に限る。複数の関連出力を
同一変数で結ぶ関係は上界に分解できないため、入れ子を通すときは明記が必要である。

### 生成した検査と Lean の範囲

```bash
export YULANG_COLLECTOR_REPORT="$(mktemp -d)/Collector.lean"
cargo test --locked --offline -j3 -p yu-core --features syntax --lib check_collector_graphs
cd lean
lake env lean --trust=0 -DwarningAsError=true "$YULANG_COLLECTOR_REPORT"
```

上記の Lean 部分は既存のビルド結果を `LEAN_PATH` に指定して実行した。
局所関数が外側の callback の許可を保持し、`for_in` の `next` と `redo` を
捕捉する例を含めて成功した。`PrerequisiteChecks.exceedsBound` は上界にない
操作を含む具体的な辞書の検査である。既存の等式を検査する証跡は上界より強く、
純粋な子を許す一般の共変規則は未証明。生成した検査の公理表示に
`sorryAx` と `Classical.choice` はなかった。既存の `UnifiedInference.sound` と
`infer_exact` の公理を再確認した。依存先を含めた全体の再ビルドは省き、下記の全体監査を実行した。

## 値制限

```yulang
my keep u v = v
our p = keep 1
if p true: p 42 + 1 else: 0
```

通常 CLI の `check --types` が `p: 'a -> 'a` を返し、`run --print-roots` は
`43` を返す。`keep(1)`、`((keep) 1)`、`keep (keep 1)` も同じ結果。
`keep (0+1)`、`keep (id id)`（`my id x = x`）には値制限がかかり、
上の二つの使い方は両立しない。局所束縛、別名、捕捉した弱い変数は
[script_weak](../../../crates/yu-core/tests/script_weak.rs)で検査した。

§4.7 の決定と衝突した箇所では、部分適用を多相に使う期待値を更新した。
共有を検査する handler には計算する引数を渡した。`h 1` で独立した残余行になる例は
[stored](../../../crates/yu-core/tests/script_rows/stored.rs)にある。
関数の形だけが分かる場合には宣言の残りの引数を推測しない。
多相 field の別名は §4.6 の決定までで、
`struct poly { call: 'a -> 'a }` はまだ `Unsupported(TypeExpression)` になる。

## 単一ファイルとモジュールの共通処理

[§2.1](../../../spec/02-declarations.md) の宣言位置をキーに関数と単純なリテラルを登録する。
単一ファイルの連続した関数だけをグループ化する処理を削除した。初期化前の値に依存する
成分は保留し、計算する束縛と観察は記述順に処理する。
[script_order](../../../crates/yu-core/tests/script_order.rs) は高階関数を経由した前方参照、
再束縛前に定義した関数の読み出し、初期化前の参照位置を検査する。
このテストだけでは、任意の関数値を渡すだけのときも全ての依存を保守的に数えることや、
全ての非計算束縛の前方参照までは確認できない。

一般のスクリプト処理では、呼び出し記法や method 名で制約生成を省略する判定を削除した。
式の `as`、ローカル束縛、戻り値の注釈は共通の出力制約を使う。文字列補間は
`%x` と `%X` に整数の要求、通常の表示に `Display` の要求を追加し、各式の行を保持する。
[annotations](../../../crates/yu-core/tests/script_rows/annotations.rs) は未使用関数の検査、
公開型、継続の再開後の値を比較する。制約生成が未対応で結果を返せない式には
実行用の検査だけが残る場合がある。

[単項 role](../../../crates/yu-core/tests/script_rows/attached.rs) は primitive の辞書について、
入力が未定の間は関連型と関連行を要求として残す。`read x = x.decode` の二つの呼び出しは
別々の辞書を選べる。同じ `x` で二度 `x.decode` を読む場合は結果変数を共有する。
実装本体は使用の有無によらず検査する。前提を持つ任意の単項辞書や任意の構造型への
一般化は未対応。開いたスキームを得た関数は、実行に必要な依存がない限り、単相の
複製を再検査しない。[arithmetic](../../../crates/yu-core/tests/script_rows/arithmetic.rs)
では `ratio (ratio x)` の二つの関連結果が独立に具体化される。

## 推論の入口

値の境界伝播、数値の精度伝播、捕捉の可視性、部分適用の値判定を共通化した。
[compile_reporting](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)
は `9db309734` で `ordered_program` と専用の具体化処理を削除した。
`check`、`check --types`、`run` は同じ driver で宣言、制約、命令列を作る。
`Unsupported` や未解決名を受け取ってスクリプト全体を別の推論器に渡す処理はなくなった。

[開いた制約の生成](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
が未対応のとき、実行用の型検査だけで通る場合がある。
[公開型の投影](../../../crates/yu-core/src/effect/nominal/syntax/script/exports.rs)は
`6ee38a2b1` で実行用のスロットや特殊化後の関数の署名を参照する処理を削除した。
宣言位置を含むキーで制約グラフの解を保存し、後続の式、`Script::schemes`、
`check --types` に共通のスキームを使う。公開型を得られない名前は
`check --types` で `…` とし、`Script::schemes` の列には含めない。
[独立の API](../../../crates/yu-core/src/effect/nominal/syntax/branch.rs) の
`compile_program`、`compile_consumer` は一階の検査を使う。
全ての式を同じ核で判定する目標にはまだ達していない。

### 制約の生成と求解が完了しない入力

`8f72de3bf` でも同じ3か所に記録を入れ、受理した開発版235件で再検査した。
記録の有無で終了状態と標準出力は全て一致した。

| 記録した条件 | 前回 | 今回 |
|---|---:|---:|
| 式の制約生成が未完了 | 86 | 68 |
| 式の求解が未完了 | 10 | 2 |
| 上の双方を含む | 6 | 0 |
| 上の少なくとも一方を含む | 90 | 70 |
| SCC の処理後にスキーム未確定の定義を含む | 235 | 34 |

前回全件に出た標準の3式は解消した。今回の34件のうち29件で式の制約生成も
未完了だった。三つのいずれかを記録した入力は75件。
`02_refs.yu` の可変参照、`fail (fs_err::not_found path)` などの定義が残る。
式の求解2件は `instant_duration_debug.yu` の原文と整形版だった。
記録されなかった160件についても、すべての判断が一つの核を経由したという
検査にはなっていない。

#### 前回の記録

`0f01b7145` の別 worktree で開発版の `check --types` に一時的に記録を加え、
基準の610件で今回の開発版が受理した235件だけを再実行した。全件で終了状態と
標準出力は記録を加える前と一致した。1入力中に何度発生しても1件と数えた。

| 記録した条件 | 該当する入力数 |
|---|---:|
| `check_expression` で `output` が `None`、診断がなく `Ok(())` で終了 | 86 |
| `check_expression` で `handler::resolve` が `None` | 10 |
| 上の双方を含む | 6 |
| 上の少なくとも一方を含む | 90 |
| `infer_rows` の `solve_groups` 後に `f.inferred.get().is_none()` の定義が残る | 235 |

最後の行は標準ライブラリを含む。全入力で
[`to_bytes`](../../../lib/std/text/str.yu) の `builtin::string_to_bytes s` と
[`and_then`](../../../lib/std/data/result.yu) の転送と本体の3式を記録した。
この3式以外の定義が残ったのは36件。式の未完了90件との和集合は95件だった。
未使用の定義も数えるため、個々の入力が実行時にその定義を使うとは限らない。
この記録だけで、残りの入力がすべて共通の核だけで判定できるとはいえない。

### 完全な型注釈と標準関数

- [多相再帰](../../../crates/yu-core/tests/script_poly.rs) の `id(x:'a):'a=x`、
  `f(x:'a,n:int):'a=if n==0: x else: f(x,n-1)` は `9a30c4766` では
  公開型を得られず、`f41170ce5` でそれぞれ `'a -> 'a`、`'a -> int -> 'a` になった。
  値の型は呼び出しごとに具体化する。タプルと list を交互に渡す相互再帰の一方で
  `ask::get()` を呼ぶと、宣言順の両方で二つとも `any -> int -> [ask] int` になる。
  実引数を使わずに推論し、使用しない定義の結果が別の型変数や具体値なら拒否する。
  実行器は抽象引数を消去できることを別に検査する。結果が複数の引数のどれにも
  なりうる注釈、構造型を含む一般の多相再帰、部分的な注釈にはこの検査を広げていない。
- [標準関数](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/library.rs) は
  console と Display、標準 prelude の junction、nondet を定義順に解く。
  スキームと Display の選択位置を保存し、次の入力では新しい構文木の位置に結び直す。
  初回と再利用時に `each` と `any` を使う関数の公開型、出力 `42` と `5`、
  ルート `([1, 2], 1)` の一致を確認した。間に同名の関数を持つ別の入力を挟んだ。
  利用側の変数を捕捉するスキームや復元できない実行計画は再利用しない。
- `5b4d64b1d` で残っていた `assert_eq_generic_public_signature.yu` の省略は、
  部分注釈と標準の遅延演算子の制約生成で解消した（本稿冒頭）。

### 宣言からの射影、構造体の引数とパーサーパターン

- [値宣言の検査](../../../crates/yu-core/tests/script_rows/exports.rs)では、
  companion 内の `point::origin`、同名の再束縛、タプルの分割、ラムダを含む record、
  `int | bool` を返す分岐で、実行用 API と型表示の両方を照合した。
  `our z = [1]` を別名から `list float` に固定したとき、先に宣言した
  `our first () = z[0]` にも `float` が届く。裸の `[]` の別名は二通りに使える。
  この検査は module 末尾の解を観察する。構築中の弱い中心の対話的な表示、
  任意の入れ子の不変な型で同じことができるかは未検査。
- 宣言済みの引数なし構造体と primitive の間の直接の cast を値・戻り値の注釈で検査した。
  未使用の cast でも、戻り値が異なる場合と `ask::get()` が残る場合は拒否され、
  その要求を捕捉して定数を返せば受理された。
  [引数の変換](../../../crates/yu-core/tests/script_casts.rs)は署名を関数の SCC より
  先に集め、本体は自身の規則を除いて検査する。`cast(x:user_id):int = x.raw` と
  逆方向の変換があるとき、`f (x:int)=x` に `user_id {raw:1}` を渡せる。
  `g (x:user_id)=x.raw` への `g (1 + 2)` と `g(id(1 + 2))` はともに `int` で
  結果は `3`。変換元に未解決の要求があるとき、下界だけでは選ばない。
  変換候補がある保留中の境界はグラフを一度複製して供給側を解く。
  変換先の型ごとに規則を索引付けし、同じ求解の保留箇所でこの複製を共有する。
  一般の union の各枝への変換、関数や構造の内部への変換は未完。
- [引数の注釈](../../../crates/yu-core/tests/script_rows/annotations.rs)では、
  同じヘッダ内の `box 'a` が共有する変数と `box _` ごとの新しい変数を区別した。
  同じ field 名を持つ別の構造体は拒否した。任意の型式を引数にする注釈は対象外。
- [文字列パターン](../../../crates/yu-core/tests/script_rule.rs)では、入力全体、
  捕捉した文字列、残りの文字列を腕内の変数に対応付けた。guard の型、腕の網羅性、
  代替パターン間の束縛の一致も検査した。反復や省略による list・opt の捕捉は未対応。
- `derives Eq` の試作は別に検証した。型引数を field に持つ構造体で
  `same: point 'a -> point 'a -> bool where 'a: Eq` を得たが、
  `derive_unknown_via_field.yu` と `derive_unsatisfied_field.yu` が
  `Unsupported` になった。Y2 `main:tests/yulang/cases.toml` はそれぞれ
  `unknown-derive-field` と `unsatisfied-derive` を求める。基準版はどちらも診断しない。
  比較対象の `6ee38a2b1` にこの試作は含めていない。

### 手書きの impl と derives Eq

`9a30c4766` で [Eq の実装の読み取り](../../../crates/yu-core/src/effect/nominal/syntax/script/attached/equality.rs)
と [本体からの前提推論](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/equality.rs)
を接続した。標準の `Eq` について、名前付き構造体の `derives Eq` が作る
比較式と手書きの `impl Eq` を同じ member として読み、同じ制約グラフで解く。
生成した比較式は構文解析を通している。実行時も同じ member の本体を使う。

```yulang
struct point 'a { value:'a }
impl Eq (point 't):
    our x.eq y = x.value == y.value
our same(x:point 'a,y:point 'a) = x.eq y
```

- [前提の検査](../../../crates/yu-core/tests/script_rows/equality_impl.rs)では、
  上の本体、`x.value.eq y.value`、`derives Eq` で同じ
  `same: point 'a -> point 'a -> bool where 'a: Eq` を得た。
  `true` だけを返す本体では明示しない限り前提が消えた。非 bool や
  操作が残る実装は使用前に拒否した。
- [委譲先](../../../crates/yu-core/tests/script_rows/annotations.rs)は
  `via key` の場合に `key` だけが比較と前提に寄与した。閉じた field の型に対する
  `impl Eq (list str)` を後置しても解決できた。組み込みの
  [list int の比較](../../../crates/yu-core/src/recursive/branch/vm/lists/equality.rs)
  は長さと要素列を照合し、連結位置の異なるリストが一致する例を検査した。
- Y2 の診断用入力2件は `9a30c4766` から意図して拒否する。元の成功はどちらも公開宣言なし。
  `derive_unknown_via_field.yu` の `missing` に `UnknownDeriveField`、
  `derive_unsatisfied_field.yu` の `Eq` に `UnsatisfiedDerive` を確認した。
  [集計器](../../../tools/census/inference_time/measure.py)はファイル、終了状態、
  出力、原因の組を検査する。他のエラーへの変更を許さない。
  Y2 の補足位置やエラー文の完全な再現は未対応。
- 手書きの `where` はこの経路では型引数に対する `Eq` が対象。
  任意の role、再帰する辞書、enum や error の導出、任意の入れ子の型への拡張、
  生成した member と実行器の Lean による対応証明は対象外。

### 入口を統合する前の実験

部分適用の変更前に、この試行を飛ばす実験を行った。既存の開発ビルドの集計で
成功した216件と表示に省略のある10件は出力が一致したが、`yu-core` の次の
11件のテストが失敗した。実験用の変更は破棄した。

| テスト | 件数 | 観察した差 |
|---|---:|---|
| script_aliases | 2 | 式中の `as flag` と単項の role `Decode` の署名が未対応 |
| script_modules | 1 | 子モジュール内のエラーで発生元ファイルが欠ける |
| script_order | 4 | 推移的な初期化前参照、前方参照、呼び出しの診断位置、result の表示 |
| script_rows | 2 | 入れ子の `ratio (ratio x)` の制約と `twice` の前方参照 |
| script_surface | 1 | 16進表示への不適合の診断種別 |
| scripts | 1 | 未使用の再帰関数本体の診断種別 |

同じ実験を `48c6e529b` に対して行った。別 worktree の `compile_reporting` で
`ordered_program` の試行を飛ばし、未解決名の持ち越しを空にした。下記の Rust テストで
1,171件成功、1件失敗。失敗は `script_order` の
`constructors_consumers_roles_and_shallow_actions_use_the_same_entry` 内の
`result` 表示の比較。この比較より後にある単項辞書と shallow handler の例も
実験版 CLI で別に動かし、`(0).decode` は `true`、`(1).decode` は `false`、
`run.finish` は `[7, 8]` を確認した。実験用の変更を取り除き、通常の入口は維持した。

開発ビルドで通常版と実験版の610件は成否・公開型出力が全て一致。
成功217件、型表示に省略のあるもの10件、拒否383件。
両方が拒否した4件で最初の診断が異なった。下表ではパスの違いを除いた。

| 入力 | 通常版 | 実験版 |
|---|---|---|
| `my_private_constructor_pattern.yu` | `Unknown("owner")` | `Unsupported(PatternPathTail)` |
| `spec/03-expressions__L303.yu` | `Unknown("parse")` | `Unknown("render")` |
| `spec/03-expressions__L311.yu` | `Unknown("xs")` | `Unknown("map")` |
| `spec/06-roles__L69.yu` | `Unknown("Add")` | `Unknown("int")` |

### 単項 enum の観察結果（`ff1e37594` 時点）

決定（2026-12-15）に従い、`run --print-roots` は `result` を含む単項 enum について
子の表示の最外層に空白があれば `親(子)`、なければ `親 子` とする。
Y2 `a58eefc31` の `crates/poly/src/dump/type_format.rs` の `Rendered.has_bare_space` と
`type_format/formatter.rs` の `render_con` に基づく。Y2 の値の表示にも
`crates/evidence-vm/src/runtime/format.rs` に同様の判定と常に括弧を付ける方式がある。

- `result::ok false` と `result::err 2` は無関係な宣言の有無に依存しない。
- `opt::just box::empty` と `opt::just(box::full 7)` は実行時に選んだ子で区別する。
  さらに外側に適用すると `box::full opt::just(result::ok 7)` のようになる。
- 引用符、tuple、list の内部の空白は数えない。`say` とエラー値の書式、公開型は従来どおり。
  [script_order](../../../crates/yu-core/tests/script_order.rs) に例を追加した。
  既存の期待値は決定と衝突した `result` と二重の `opt` の観察結果だけを変更した。

### 構成子の正書法を広げた後の照合

[§7.6](../../../spec/07-display.md) と [作業メモ](../../plan/2026-12-15-value-display-orthography.md)
に従い、`94f0f459a` と変更後の CLI をそれぞれ dev でビルドした。
`python3 tools/census/check_types_census.py OUT --migrated --bin BIN` の出力を
`corpus/` 以下の相対パスで対応付けた。610 件すべてで入力の内容と
`check --types` の標準出力が一致した。`…` を含む表示もそのまま比較した。

| 対象 | 成功（`…` なし） | 成功（`…` あり） | エラー |
|---|---:|---:|---:|
| `94f0f459a` | 217 | 10 | 383 |
| 正書法を適用後 | 219 | 10 | 381 |

終了状態の差は `spec/03-expressions__L9.yu` と `spec/04-types__L88.yu` の 2 件。
どちらも公開宣言はなく、無名 record のルート表示を作る段階の `Unsupported` が解消した。
後者は `run --print-roots` で `{x: 3, y: 2}` と `{x: 1, y: 2}` を返す。
無名 record を構成子の中やルートで表示できても、単独の `Display` 実装は増えない。
`script_rows::console` でこの境界も検査した。

## 局所宣言と積の注釈

[局所関数](../../../crates/yu-core/tests/script_rows/lexical.rs) の8件では、未使用の本体、
参照の順序、外側との再帰、相互再帰、弱い変数、捕捉した計算引数と callback、handler の
再設置を検査した。相互再帰の呼出回数を2回から1,000回に増やしても命令語数は同じで、
実行は深さの予算2,048で確認した。この検査から定数スタックでの実行は導けない。

[積の注釈](../../../crates/yu-core/tests/script_rows/annotations.rs) の4件では、
穴と引数の相関、数値の変換、遅延引数の評価回数、使わない本体の誤り、再設置時の
行を検査した。2要素の引数に3要素を渡す閉じた呼び出しの `Arity` と、関数本体の制約が
矛盾する場合の `InconsistentTypes` は既存のテストどおりである。

| 公開名 | 原文と整形版で `…` から変化した型 |
|---|---|
| `total_amount` | `'a [amount, 'r] -> ['r] list 'a` |
| `listen` | `'a ['r[_]] -> str -> ['r] ('a, str)` |

[比較器](../../../tools/census/inference_time/measure.py)の単体検査は
`python3 -B -m unittest discover -s tools/census/inference_time` で2件成功。
この段階では6入力で省略が残っていた。対象は `same`、`check_same`、`classify_parser_pattern`、
`classify_parser_pattern_rest`、`point::origin`。型が得られなかった入力すべてが
正しいプログラムかどうかは調べていない。

## 検査したコマンド

```bash
cargo fmt --all -- --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo clippy --no-deps -p yu-core -p yu-playground --lib --tests --all-features --offline --locked -j3 -- -D warnings
CARGO_PROFILE_TEST_DEBUG=0 RUST_TEST_THREADS=2 cargo test --locked --offline --no-fail-fast -p yu-core -p yu-playground --all-features --lib --tests -j3
cd lean
lake build --wfail
lake env lean --trust=0 Audit.lean
lake build --wfail Yulang.UnifiedInference
lake env lean --trust=0 -DwarningAsError=true Yulang/UnifiedInference.lean
printf 'import Yulang.UnifiedInference\n#check Yulang.UnifiedInference.sound\n#print axioms Yulang.UnifiedInference.sound\n' | lake env lean --trust=0 --stdin
```

`8f72de3bf` で整形、依存グラフ、workspace の型検査、指定2パッケージの Clippy、
計測器の単体テスト5件が成功。`yu-core` と `yu-playground` の
`--all-features --lib --tests -j6` は1,283件成功、失敗0件。
既存の期待値は変更していない。Rust の `check_collector_graphs` が出力した
Lean の検査も `--trust=0 -DwarningAsError=true` で実行した。

`0f01b7145` の整形と依存関係、workspace の型検査、指定2パッケージの Clippy、
計測器の単体テスト5件は全て成功。`yu-core` と `yu-playground` の
`--all-features --lib --tests -j8` は1,274件成功、失敗0件。
これには操作の引数24件と遅延演算子6件を含む。
標準の `assert` の引数をユーザー定義の腕で強制する例は §5.1 の決定に従い
拒否を検査し、明示した腕が最外の処理より優先される例では引数を呼ばない。
`fefd4108f` では宣言直後に字下げを戻した位置の prefix を通常の式と同じく
扱い、`yu-syntax` は1,745件成功、手動計測1件除外。
通常 CLI の `act` 後の `assert true` と `type` 後の `not true` はそれぞれ
`()` と `false` を返した。文書コメント内の非空の Yulang fence を含む入力で
`parse_file` が停止する既存の問題はこの変更の対象外。

以前のフォーマット、依存関係、workspace の型検査、指定2パッケージの Clippy は成功。
Rust は `6ee38a2b1` で1,213件、`9a30c4766` で1,223件、`5b4d64b1d` で
1,236件成功。いずれも失敗0件。`5b4d64b1d` までの追加は標準スキームの再利用1件、
引数への変換10件、完全な注釈の公開型と相互再帰の行2件で、既存の期待値は維持した。
`python3 -B -m unittest discover -s tools/census/inference_time -v` の5件も成功。
Rust から出力した制約も Lean に渡して `--trust=0` で検査した。
今回の Lean は既存の依存モジュールを再利用して `Yulang.UnifiedInference` と
`Yulang` をビルドし、`Audit.lean` を再実行した。出力に `sorryAx` はない。
`5b4d64b1d` 以前の依存先を含む Clippy は
`chasa-recover` の既存の警告5件で失敗した。その時点では構文解析器を変更していない。
前回の Lean は21ジョブで対象モジュールをビルドし、`sound` の公理は
`propext` と `Quot.sound`。前回の全体のビルドは初回に時間制限に達し、
再実行で9,828ジョブが完了した。`Audit.lean` の出力に `sorryAx` はない。
既存の別の定理には `Classical.choice` への依存がある。
定理の入力は形と宣言段の情報を受け取ったブロックで、生成した制約の解を仮定する。
Rust の全経路との対応、充足可能性の判定、Yulang 全体の健全性は未検証。

## 宣言的な判断と具体化の一致

同じ `Yulang.UnifiedInference` の `Block.Typing` は式の型判断、束縛、環境、行の和で
定義した。`infer_exact` は任意の外側の割り当てのもと、環境の変数ごとに参照可能な
型が一致するとき、伝播後のスキームの具体化とこの判断が同値であることを示す。
`sound` はその順方向を使用する。両定理の公理は `--trust=0` で `propext` と `Quot.sound`。
値の段で止まるかの情報は両側とも同じ入力を使う。Rust で追加した局所再帰の成分分割、
タプル注釈の変換、任意の操作の payload の正しさはこの同値の対象外である。

## Lean の境界伝播と具体化

同じ `Yulang.UnifiedInference` の `infer` に
[局所変数の境界伝播](../../design/2026-12-15-unified-inference.md#局所変数の境界伝播)
を組み込んだ。上の Lean の2コマンドを再実行し、`--trust=0` で
`sound`、`Projection.propagate_exact`、`specialize_exact`、`infer` の
`#print axioms` はいずれも `propext` と `Quot.sound`。
全体の監査でも上の三つの定理について同じ結果を得た。

- `bothUses` は部分適用を一度保存し、操作の要求と純粋な値の二通りで適用する。
  `Projection.locals` を生成直後と伝播後に評価すると33個から0個になる。
  戻り値を純粋な unit に具体化すると、要求ありでは偽、両方とも純粋なら真になる。
- `caught` は要求一つを境界で包み、同じ操作を捕捉する。応答・結果は unit。
  許可された場合は捕捉でき、許可されない場合だけ保護後の重みを持つ出現が
  結果行に必要十分であることを、任意の許可、境界、結果行について検査した。
  実行可能な検査では負の重み、同じ境界での相殺、異なる境界で相殺しない例も扱った。
- 解けない制約は残す。変数が構成子の中に残る場合、選言をまたぐ場合、
  再帰する行の一般の場合に消去の完了は保証していない。

### 符号付き行の下界を右辺から伝播する検査

`612346b15` は [§8 の伝播](../../design/2026-12-15-unified-inference.md#行の右辺から局所変数までの伝播)
を同じ `Projection.propagate` に加えた。保護と解除の重み、残余に残せる出現の条件、
変数を含まない行との和を含む制約でも、任意の外側の割り当てで変換前後の解が一致する。
`--trust=0` と警告のエラー化でファイルを検査し、`Projection.propagate_exact`、
`infer_exact`、`specialize_exact`、`sound`、`infer` の公理は `propext` と `Quot.sound`。
任意の二つの行変数への分配や再帰する制約の完全な消去、今回の Rust の公開型の射影と
Lean の制約の対応はこの定理に含まれない。

### 開いた行との和と複数の上界

`751555490` は `L ⊆ H ∪ T(x)` の `H` に外側の行を許し、直接の上界があるときに
各上界での検査に置き換える。和の両枝に同じ `x` が現れる場合はこの規則で消去しない。
`withSibling` は二つの上界のうち一方だけが異なる境界で解除された場合の不成立を検査する。
`Projection.row_meet`、`Projection.testBounds_exact`、`Projection.Upper.exact` と
`Projection.propagate_exact`、`infer_exact`、`specialize_exact`、`sound`、`infer` を
`--trust=0 -DwarningAsError=true` で検査した。公理は `propext` と `Quot.sound` のみ。
Rust で今回追加した完全な注釈や変換境界の正しさはこの証明に含まれない。

### 一般化した定義を利用側に渡す場合

`e7044767e` の `infer_bind_exact` は、一括で推論したブロックの具体化と、
別々に推論した定義と利用側の解の存在条件の同値を与える。
`EnvRel.generalizeValue` では、任意の具体化を取る前に評価値を一つ選ぶ。
閉じたブロックの `sound_bind_closed` は、値制限を満たし一般化に成功したこと、
定義のスキームに少なくとも一つ解があること、利用側の解があることから
任意の深さの安全性を導く。未使用の定義でも解の存在条件は省けない。
`Yulang.UnifiedInference` と `Yulang` を既存の依存モジュールで再ビルドし、
`--trust=0 -DwarningAsError=true` で検査した。`1e9dd6512` の `Audit.lean` は
`--trust=0` で通り、出力に `sorryAx` はない。この3定理と `sound` で使う公理は
`propext` と `Quot.sound`。この証明の操作は同じ atom の受け渡しに限られ、
今回の Rust の高階の操作を含まない。

### 有限の候補と最小解の構成

`a36044ea7` の [統合モデル](../../../lean/Yulang/UnifiedInference.lean) と
`Yulang.lean` を既存の依存先と合わせて `--trust=0 -DwarningAsError=true` で
ビルドし、同じ設定で [全体監査](../../../lean/Audit.lean) を実行した。
出力に `sorryAx` はなく、統合モデルの16定理が使う公理は `propext` と `Quot.sound` のみ。

- `checkInstance_exact` は有限の候補の判定を、矢印内の行を含めて集合による解釈と結ぶ。
  局所変数が残れば `none`。重複や列の順序で集合の包含判定は変わらない。
- `infer_solvable` は閉じたブロックで判定が真偽を返したとき、真であることと
  型付けが存在することの同値を示す。結果型をあらかじめ与える必要はない。
- `leastResult_closed` の前提は、閉じたブロックの推論結果に対して
  `Projection.leastResult` が `some result` を返すこと。この結果に型付けがあり、
  任意の有限深さで実行が安全で、他のすべての型付けの結果以下になる。
  他の型付けの行に有限性を仮定しない。全入力での構成成功、Rust の構文からこの
  モデルへの変換、今回の構成子と辞書の処理までの対応は証明していない。
