# Yumark の重み付き組版（2026-12-17）

対象は `683ef24bd`。[方針を記述する例](../../examples/README.md#原稿で組版方針を指定する)、
[重みの定義](../../spec/yumark.md#重みを指定する組版確定固定行高の選択肢)、
[計算と探索の設計](../design/yumark-typesetting.md#重み付きの組版と段落間隔)を参照。

## 窓辺の猫

[原稿](../../examples/yumark_window.yu)は見出しの `title` と本文の `str` を別々の
`RenderBlock` で受ける。各段落は `part` の `head` と `text` に変換する。
`check --types-full` で `doc` の `RenderBlock(title, …)` の要求と
`layout: () -> flow_box` を確認した。試作で `list part` の要素を
`enum part = heading str | body str` とした形は文書の定義で `InconsistentTypes` となった。
この別の推論問題は今回の変更に含めていない。

[紙面](../../examples/yumark_window.json)は本文幅 140 pt、高さ 124 pt、字号 14 pt、行送り 22 pt。
標準の 0.25 行の空きに対し、各ページで本文 5 行を置いた残りは行送りの 636/1000 倍である。
間隔の千分の一単位の整数を a、b とすると、縦の費用は正規化前に
`(636 − a − b)² + 10 ((a − 250)² + (b − 250)²)` となる。両方とも 261 で最小となる。
PDF で段落が替わる行の基線間隔は 27.742 pt、ほかの行は 22 pt と一致した。

| 変えた値 | 総ページ数 | 2 ページ目の先頭 2 行 |
| --- | --- | --- |
| `tail:0` | 2 | 猫はじっと見てい ／ る。 |
| `tail:16` | 2 | た。猫はじっと見 ／ ている。 |

[前回の原稿](2026-12-17-yumark-joint.md#改ページのために一行増やす)でも、見出しを加えず
段落間隔を 0 にして同じ変化を確認した。見出しを加えた見本の PDF の SHA-256 は
`d6ddb96cfb8152e6396e88ba6d87d3421cc91a2eb83b610a40c6c3b981f0b608`。
両ページを画像化して目視した。最後の段落の最初の文字にリンクを置き、注釈が実際の
基線を含み、文字と位置が変わらないことを検査した。見出しで終わる原稿は解なし、
最小間隔が標準を超える原稿は方針の不正として区別した。

## 検査内容

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings` は成功。
- `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --example typeset`
  は 664 件成功。`cargo test --locked -p yu-core --lib typeset::policy` は 1 件成功。
  後者は三つの間隔を個別に 1〜4 で全列挙し、重み、標準、残りの高さを変えた
  684 条件で二分探索の結果と照合する。
- [PDF 検査](../../tools/census/yumark_pdf.py)は[以前と同じフォントとコマンド](2026-12-17-yumark-pdf.md#二ページの検査)で成功した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
  Lean CI の実行例 13 本が成功。Yulang 105,913 宣言、SpecExamples 41 宣言を監査した。
  [WeightedLayout](../../lean/Yulang/WeightedLayout.lean)の `balanced`、`Gap.best`、
  `Sheet.correct`、`Sheet.impossible` に使われる公理は
  `propext`、`Quot.sound`、`Classical.choice` の範囲である。
- 下記の照合で [LineBreaking](../../tools/census/LineBreaking.lean) は二段階 2,716 件、
  同時最適化 2,640 件、[WeightedLayout](../../tools/census/WeightedLayout.lean) は
  重み付き 720 件で一致。重み付きでは等幅の和文の段落ごとの行末と各ページの行数、
  解なしを比較した。別に一時的な Python の列挙器で 1〜5 段落、合計 10 字以下の入力を
  1,000 件生成し、改行・改ページと小範囲の間隔の全列挙に対して Rust の選択が一致した。

```sh
out=${CARGO_TARGET_DIR:-target}
bin=$(realpath "$out/debug/examples/typeset")
cd lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/LineBreaking.lean "$bin"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/WeightedLayout.lean "$bin"
```

証明は計測済みの区間からの遷移列を対象とする。フォント測定、全入力での Rust との対応、
均等配分の交換論法、二分探索と PDF への変換は未証明である。統合定理 §6 の未対応 4 項目
（一般の宣言解決、role 辞書、一般の payload、Rust の伝播とスキームの対応）に変化はない。

## 回帰と時間

release CLI で現行 examples 51 本と playground 11 本の `check --types-full` と
`run --host native --print-roots` が成功した。[Y2 原文](../../tools/census/raw_runs.md)は
実行時の fixture 置換を含む。runtime 91/128 本成功、標準出力一致 72 本、負例の診断一致
24/28 本。examples 29/34 本成功、標準出力一致 25 本。
[固定 610 件](../../tools/census/runs.md)は型検査成功 312、失敗 298。
作業先のパスをそろえると前回の結果と全項目が一致し、[診断の内訳](2026-12-17-yumark-pagination.md#回帰と計測)も同じである。
実行成功 296、実行時失敗 16 で、[既存の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
と各入力で実行の成否が一致した。

`tools/census/inference_time` の release 計測を CPU 19 で行った。入力ごとの 3 回の中央値を
合計すると、公開型をすべて表示できる共通の 193 件の推論は基準版 `301c0cfdf` が
52.951 ms、今回が 46.807 ms。今回の型検査成功 312 件の推論は 154.474 ms。
正常終了して Y2 の保存値がそろう 264 件の推論は 138.071 ms、実行は 84.627 ms。
同じ入力の Y2 の保存値は build_poly が 74,224.400 ms、実行が 14,757.864 ms。
Y2 とは計測範囲が異なる。この計測に PDF 組版の時間は含まれない。
