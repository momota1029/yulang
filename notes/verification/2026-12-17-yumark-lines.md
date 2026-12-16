# Yumark の等幅行分割と改ページ（2026-12-17）

対象は `1beb7e528`。[行分割の規則](../../spec/yumark.md#等幅での行分割確定最初の核に限定)と
[計算の設計](../design/yumark-typesetting.md#等幅での行分割と改ページへの接続)を参照。

## 二段落を一度描き、二つの行幅で組む

[原稿](../../examples/yumark_blocks.yu)の末尾の二つの `say` を出力用の処理に置き換え、
段落ごとに UTF-8 のバイト数と本文を出力する。本文中の改行も長さに含める。
この経路では、同じ標準出力にほかの文章を混ぜない。`--flow` は実行例用の入力形式である。

```sh
d=$(mktemp -d)
sed '/^say /,$d' examples/yumark_blocks.yu > "$d/doc.yu"
cat >> "$d/doc.yu" <<'YU'
my emit (s:str) = {say (std::text::str::to_bytes s).len; say s}
layout().paragraphs.map emit
YU
cargo run --locked -p yu-core --features syntax --bin yulang -- run "$d/doc.yu" --host native > "$d/paragraphs"
cargo run --locked -p yu-core --example typeset -- --flow 6 3 < "$d/paragraphs"
cargo run --locked -p yu-core --example typeset -- --flow 16 3 < "$d/paragraphs"
```

ページの高さを 3 行にすると、6 列では次のように 2 ページを使う。
16 列ではそれぞれの段落が 1 行に収まり、1 ページになる。

```text
--- 1 ---
行間と
余白
--- 2 ---
0 < x
&& x <
1
```

文字列を引数に直接渡す場合は `cargo run --locked -p yu-core --example typeset -- 5 3 "a a a a aaaa"`。
左から詰めた場合の行幅は 5・1・4 で、最終行を除いた余白の二乗和は 16 となる。
選ばれた 3・3・4 では 8 となる。
幅 4、高さ 2 で「一二三四五六」を渡すと `NoPagination`、
幅 4 で `abcde` を渡すと `TooWide` となる。

## 検証

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo clippy --locked -p yu-core --no-deps --example typeset --test typeset
cargo test --locked -p yu-core --features syntax --test pagination --test typeset --test script_rows --test list_program --example typeset
cargo build --locked -p yu-core --example typeset
bin="${CARGO_TARGET_DIR:-$PWD/target}/debug/examples/typeset"
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/LineBreaking.lean "$bin"
```

- 以上の検査は成功。Rust は 660 件。[比較テスト](../../crates/yu-core/tests/typeset.rs)では
  1〜6 個の区間を 3 種から選び、1〜8 列の 8,736 入力で全分割を列挙した。
  改行位置、費用、解なしが一致した。別に和文 10 万文字を 80 列、50 行で 50 ページに組んだ。
- [Lean の核](../../lean/Yulang/LineBreaking.lean)の新しい 6 定理が依存する公理は
  `propext`、`Classical.choice`、`Quot.sound` の範囲。監査は Yulang 105,646 宣言、
  SpecExamples 41 宣言を通過し、Lean CI の実行例 13 本も成功した。
- [照合器](../../tools/census/LineBreaking.lean)は幅を与えた Lean の区間列と
  Rust が文字列から求めた結果を 2,716 入力で比較した。成功時は段落ごとの行末バイト位置、
  横方向の費用、ページの行数列と縦方向の費用を照合した。失敗時は行に収まらない場合と
  改ページできない場合を区別した。

証明は測定済みの区間列から始まる。Unicode の測定、Rust の探索の枝刈りを含む全入力での対応、
実フォントでの配置と PDF 出力は未証明。組版は描画後に行うため、型推論の統合定理 §6 の
未対応 4 項目（一般の宣言解決、role 辞書、一般の payload、Rust の伝播とスキームの対応）は変化なし。

## 回帰と時間

現行の examples 49 本、playground 11 本は release CLI の `check --types-full` と
`run --print-roots --host native` が成功した。ファイル編集例は複製先で実行した。
[Y2 原文](../../tools/census/raw_runs.md)は実行時の fixture 置換を含む。runtime 91/128 本、
examples 29/34 本が正常終了し、標準出力の一致はそれぞれ 72 本、25 本。負例の診断一致は 24/28 本。
[固定 610 件](../../tools/census/runs.md)は型検査成功 312、失敗 298。
出力先の絶対パスをそろえると前回の結果ファイルと全項目が一致した。
[診断別の件数](2026-12-17-yumark-pagination.md#回帰と計測)も同じである。
実行成功 296、実行時失敗 16。[各入力の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
と実行の成否が一致した。

`tools/census/inference_time` の release 計測を CPU 19 で行い、入力ごとの 3 回の中央値を
合計した。基準版 `301c0cfdf` と今回の版で公開型がすべて表示される共通の 193 件の
推論は 60.138 ms と 50.138 ms。今回の型検査成功 312 件では 165.571 ms だった。
正常終了して Y2 の保存値がそろう 264 件の Y3 の推論は 147.718 ms、実行は 87.174 ms。
同じ入力の Y2 の保存値は build_poly が 74,224.400 ms、実行が 14,757.864 ms。
Y2 とは測定範囲が異なる。この計測には今回追加した行分割と改ページの処理時間を含まない。
