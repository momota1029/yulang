# 統合中の型推論の検証範囲

2026-12-15 · 実装 `367c4c240`。[核の定義と健全性の目標](../../design/2026-12-15-unified-inference.md)、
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

## 推論の入口

値の境界伝播、数値の精度伝播、捕捉の可視性、部分適用の値判定を共通化した。
[compile_reporting](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)
では依然として最初に `ordered_program` を試す。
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

現在の CLI でも、単独の `ok false` は `result::ok false`、同じ式の後に
`my h {x=0} a = a` を書くと `result::ok(false)` になる。
Y2 `a58eefc31:tests/yulang/cases.toml` では result を括弧つきで表示する。
現行の `script_order` と `script_modules` は経路ごとに異なる表示を検査する。
この表示の期待値は変更していない。

## 検査したコマンド

```bash
cargo fmt --all -- --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo clippy --no-deps -p yu-core -p yu-playground --lib --tests --all-features --offline --locked -j3 -- -D warnings
CARGO_PROFILE_TEST_DEBUG=0 RUST_TEST_THREADS=2 cargo test --locked --offline --no-fail-fast -p yu-core -p yu-playground --all-features --lib --tests -j3
cd lean
lake build --wfail Yulang.UnifiedInference
lake env lean --trust=0 -DwarningAsError=true Yulang/UnifiedInference.lean
printf 'import Yulang.UnifiedInference\n#check Yulang.UnifiedInference.sound\n#print axioms Yulang.UnifiedInference.sound\n' | lake env lean --trust=0 --stdin
```

フォーマット、依存関係、workspace の型検査、指定2パッケージの Clippy は成功。
Rust の指定対象は1,165件成功、失敗0件。依存先を含む Clippy は
`chasa-recover` の既存の警告5件で失敗した。構文解析器は変更していない。
Lean は21ジョブで対象モジュールをビルドし、`sound` の公理は
`propext` と `Quot.sound`。全 Lean モジュールと全体の `Audit.lean` は未実行。
定理の入力は形と宣言段の情報を受け取ったブロックで、生成した制約の解を仮定する。
Rust の全経路との対応、充足可能性の判定、Yulang 全体の健全性は未検証。
