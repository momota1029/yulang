# Yulang のスクリプト

リポジトリ直下で実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
target/debug/yulang run examples/09_optional_record_args.yu
target/debug/yulang run examples/playground/list-update.yu
target/debug/yulang run web/playground/examples/yulang2-button.yu
cargo test --locked -p yu-core --features syntax --test scripts
```

`run` は標準出力に書かれた内容を表示する。例えば既定引数の例では
`6`、`2`、`12`、`12` が順番に出る。入力に `-` を指定すると標準入力を読む。
`run --print-roots` でトップレベルの各式の結果も表示できる。
`check` は同じコード生成までを行い、ホストへの出力を実行しない。

## 移植元と照合

移植元は `yulang2-oracle`（`a58eefc31`）の `examples/` と
`web/playground/src/main.ts` の 19 例。公開例で REPL の表示に依存した箇所は
`say` を付けた。変換宣言の例は往復後の値 `7` を表示する。
playground のうち既にパーサーの検証対象になっていたソースは
[`web/playground/examples/`](../web/playground/examples/) から直接読み込む。
出力とエラーの照合は [scripts.rs](../crates/yu-core/tests/scripts.rs) にある。

## コンパイラの範囲

[スクリプトの入口](../crates/yu-core/src/effect/nominal/syntax/script.rs) は
閉じたプログラムを特殊化する。タプル、リスト、レコードの構造と選ばれる分岐が
コンパイル時に確定する場合に、各要素の計算を既存の単相化コンパイラに渡す。
閉じた局所的な可変束縛では、更新前の値を参照する式はそのままにして、
更新後の読み出しだけを新しい値に向ける。任意の参照の脱出は扱わない。

この入口では関数の本体を適用時に展開する。未使用の関数や選択されなかった分岐の
型検査、一般の再帰、モジュール全体の検査には未対応。
`check` の成功が保証する範囲もこの特殊化で辿った部分に限られる。
[Lean の検証範囲](../lean/Fresh/Coverage.md) は別に記載している。
