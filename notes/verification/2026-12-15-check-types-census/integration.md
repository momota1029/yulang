# 統合中の型推論の検証範囲

2026-12-15 · 実装と計測 `ad55f12b6`、Lean `acd2a9133`。[核の定義と健全性の目標](../../design/2026-12-15-unified-inference.md)、
[610入力の比較と推論時間](timing.md)。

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
[公開型の投影](../../../crates/yu-core/src/effect/nominal/syntax/script/exports.rs)にも
実行用のスロットや再帰関数の署名を参照する処理がある。
[独立の API](../../../crates/yu-core/src/effect/nominal/syntax/branch.rs) の
`compile_program`、`compile_consumer` は一階の検査を使う。
全ての式を同じ核で判定する目標にはまだ達していない。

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
6入力で省略が残る。対象は `same`、`check_same`、`classify_parser_pattern`、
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

フォーマット、依存関係、workspace の型検査、指定2パッケージの Clippy は成功。
Rust の指定対象は1,189件成功、失敗0件。以前の依存先を含む Clippy は
`chasa-recover` の既存の警告5件で失敗した。構文解析器は変更していない。
Lean は21ジョブで対象モジュールをビルドし、`sound` の公理は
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
