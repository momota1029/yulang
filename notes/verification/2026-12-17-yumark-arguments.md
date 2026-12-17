# 実行時に描画先を選ぶ原稿の検証（2026-12-17）

対象は `351661f3d` に載せた `36a5a74fb`。[手順](../../examples/README.md#同じ原稿から-html-と印刷用の段落列を出す)の
[原稿](../../examples/yumark_cli.yu)で、引数を渡さずに型検査を行い、実行時に二つの出力を選んだ。
原稿の公開型は[前回](2026-12-17-yumark-manuscript.md)と同じである。

```text
build: 'a -> ['e, manuscript 'b] 'c where 'a: Render('b, effects = 'e), 'a: Format(block = 'c)
```

## どこで拒否するか

- `impl RenderBlock paper str` を除いて HTML を指定した場合と、
  `impl RenderBlock html str` を除いて印刷を指定した場合の両方を release CLI で試した。
  `check --types-full` と `run` はどちらも `Unknown("RenderBlock")` で終了し、標準出力は空だった。
- [実行器の回帰テスト](../../crates/yu-core/tests/script_rows/manuscript.rs)では
  コンパイルを一度だけ行い、描画先の変更、不足した引数、余分な引数、引数なし、
  再度の HTML 出力を照合した。[CLI のテスト](../../crates/yu-core/tests/cli_input.rs)では
  空文字列、空白入りの引数、日本語、区切り以後のオプション、別ファイルからの取得、
  ホストに届く前に操作を捕捉する例も検査した。UTF-8 として不正な引数は手元の Linux で
  CLI が診断した。
- HTML の二段落目は `<p>0 &lt; x &amp;&amp; x &lt; 1</p>` となった。
  印刷用出力を IPAex 明朝で PDF に組み、本文の `0 < x && x < 1` を取り出した。
  位置表の 19 件から原稿の該当バイトを順に取り出すと二段落の本文に一致した。
  `tools/census/yumark_pdf.py` と `tools/census/yumark_positions.py` も成功した。

## Rust と Lean

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings
cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --test script_modules --test cli_input --test scripts --test script_lists --test script_reference_annotations --example typeset
```

以上が成功し、対象を絞ったテストは 810 件通過した。Lean は `lake build --wfail` と
`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、CI の実行例 13 本が成功。
[Dispatch.sound](../../lean/Yulang/ManuscriptDispatch.lean) の公理は
`propext`、`Classical.choice`、`Quot.sound`。組版の Rust と Lean の照合は
二段階 2,716 件、同時 2,640 件が一致した。

[証明の範囲](../design/yumark-typesetting.md#実行時の引数と描画先2026-12-17)は
与えられた照合関数と取得・描画の列に対するもの。§6 の未対応は一般の宣言解決、
role 辞書、一般の payload、Rust の伝播とスキームの対応の 4 件で変わらない。

## 回帰と時間

現行 examples 53 本と playground 11 本が release CLI の `check --types-full` と
`run --host native --print-roots` に成功した。[Y2 原文](../../tools/census/raw_runs.md)は
runtime が 91/128 本成功、標準出力一致 72 本、負例の診断一致 24/28 本。
fixture なしが 66/101 本成功、Y2 と同じ置換ありは 25/27 本成功。
examples は 29/34 本成功、標準出力一致 25 本。

[固定 610 件](../../tools/census/runs.md)は型検査成功 312、失敗 298。
作業先の絶対パスをそろえると前回と同じ基準の全件に一致した。
[失敗の内訳](2026-12-17-yumark-pagination.md#回帰と計測)の上位は
Unknown 127、InconsistentTypes 57、Syntax 43、Unsupported 39。
実行は成功 296、実行時失敗 16。[各入力の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
との成否の差はなかった。

`tools/census/inference_time` の release 計測で、各入力 3 回の中央値を合計した。
推論の比較は CPU 19 に固定した。共通して完全な公開型が出た 193 件の推論は
基準版 `301c0cfdf` が 137.570 ms、今回が 121.828 ms。今回型検査に成功した
312 件の推論は 412.311 ms。正常終了して Y2 の保存値もある 264 件では
推論 364.012 ms、実行 119.055 ms。Y2 の保存値は build_poly 74,224.400 ms、
実行 14,757.864 ms で計測範囲が異なる。計測中は別のビルドも並行しており、前回との速度差は評価しない。
固定集合に今回の原稿は含まれず、
引数の取得や出力切り替えの費用はこの比較からは分からない。
