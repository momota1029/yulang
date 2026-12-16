# Yumark の字形から PDF まで（2026-12-17）

対象は `b0de19d4f`。[原稿](../../examples/yumark_paper.yu)で改ページ案の余白の二乗和を
計算し、二つの値を本文に埋め込んだ。[再現手順](../../examples/README.md#yumark-の原稿を-a5-の-pdf-に組む)
と[字形と組版の境界](../design/yumark-typesetting.md#実フォントの字形と-pdf)を参照。

## 二ページの検査

[設定](../../examples/yumark_paper.json)は A5（419.53 × 595.28 pt）、左右 48 pt、上下 68 pt、
字号 11 pt、行送り 20.5 pt。次のコマンドで [PDF の検査](../../tools/census/yumark_pdf.py)を実行した。
MuPDF の `mutool`、Poppler の `pdffonts` と Python の pypdf 6.9.2 を使用した。

```sh
cargo build --locked -p yu-core --release --features syntax --bin yulang
cargo build --locked -p yu-core --features pdf --example typeset
out=${CARGO_TARGET_DIR:-target}
python3 -B tools/census/yumark_pdf.py "$out/release/yulang" "$out/debug/examples/typeset" \
  /usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf \
  /usr/share/fonts/truetype/dejavu/DejaVuSans.ttf
```

- IPAex 明朝のサブセット、Unicode 対応表の埋め込みを確認した。空白と改行を取り除いて
  照合した本文は、計算結果の 17 と 9 を含めて原稿の描画結果と一致した。両ページで
  柱とページ番号は本文領域の外、本文は領域内にあり、各行の基線は指定した行送りの格子上にある。
- 二ページ目の「Yumark の改行と改ページの仕様」は二行に分かれ、各行に同じ HTTPS 宛先の
  注釈を確認した。リンクを外しても抽出した行の文字と座標は一致した。別に強制改行した
  四行の中央二行にリンクを置き、ページをまたいで一つずつ注釈が付くことを確認した。
- DejaVu Sans で幅 15 pt に `AV` は収まり、`AA` は収まらない。`fi` 全体のリンクは成功し、
  合字の途中はバイト位置付きで拒否した。IPAex 明朝で「文😀」の欠字は段落 2、範囲
  `3..7`、該当文字とともに診断した。不正な URI、UTF-8 の途中、字号 0、空の段落列も拒否した。
- 同じ環境で二度出力した PDF はバイト単位で一致した。`pdftoppm` で両ページを画像化し、
  本文、柱、ページ番号とリンクの下線を目視した。色プロファイルの検査はしていない。

| ファイル | SHA-256 |
| --- | --- |
| ipaexm.ttf | `7a306386f930fee80922f71eebf4ffe0f1ff2817da8e619230953487673d71c7` |
| DejaVuSans.ttf | `b4c632e3cdf9acc7f28758fb5a323c8524d7fc6660d46904d9b6cbe2809c419c` |
| paper.pdf | `3b57d841f12dce01e3c61c24d040346f43d57f3b0e47f9980e45ea7b2fb929fd` |

## Lean と Rust の検査範囲

[GlyphLayout](../../lean/Yulang/GlyphLayout.lean) は字形の送り幅を自然数列で受け取る。
`measured` は行末の空白を除いて出力する送り幅の和と行分割器の測定値の一致、
`chosen_fits` は求解できた各行の送り幅が指定幅以下であること、`hit_iff` は
リンクと行の共通部分の所属条件を示す。字形の輪郭のはみ出し、フォントからの字形決定、
Rust との一般の対応、PDF の座標とバイト列の正しさは未証明である。
型推論の統合定理 §6 の未対応 4 項目（一般の宣言解決、role 辞書、一般の payload、
Rust の伝播とスキームの対応）に変化はない。

- `lake build --wfail` と `lake env lean --trust=0 -DwarningAsError=true Audit.lean` が成功した。
  Yulang 105,697 宣言、SpecExamples 41 宣言を監査した。上記 3 定理の公理は
  `propext`、`Quot.sound`、`Classical.choice` の範囲。Lean CI の実行例 13 本も成功した。
- 共通の行分割器に測定処理を渡す変更の後、[等幅の照合](../../tools/census/LineBreaking.lean)
  は Lean と Rust の 2,716 件で一致した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo clippy --locked -p yu-core --no-deps --features pdf --example typeset` が成功した。
  `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --example typeset`
  は 660 件成功した。

## 回帰と時間

現行の examples 50 本と playground 11 本の `check --types-full` と
`run --host native --print-roots` が成功した。[Y2 原文](../../tools/census/raw_runs.md)は
実行時の fixture 置換を含む。runtime は 91/128 本成功、標準出力一致 72 本、負例の診断一致
24/28 本。examples は 29/34 本成功、標準出力一致 25 本。
[固定 610 件](../../tools/census/runs.md)の型検査は成功 312、失敗 298。
作業先のパスをそろえると前回と結果が一致し、[診断の内訳](2026-12-17-yumark-pagination.md#回帰と計測)にも変化はない。
実行は成功 296、実行時失敗 16 で、[前回までの記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
と各入力で一致した。

`tools/census/inference_time` の release 計測を CPU 19 で行った。入力ごとの 3 回の中央値を
合計すると、公開型がすべて表示される共通の 193 件の推論は基準版 `301c0cfdf` が
62.233 ms、今回が 54.838 ms。今回の型検査成功 312 件では 176.391 ms だった。
正常終了して Y2 の保存値がそろう 264 件の Y3 の推論は 157.402 ms、実行は 86.828 ms。
同じ入力での Y2 の保存値は build_poly が 74,224.400 ms、実行が 14,757.864 ms。
Y2 とは計測範囲が異なる。これらの時間には PDF 組版を含まない。
