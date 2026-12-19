# 図をプログラムで作り、型を調べて論文を組む

2026-12-19。対象は `9b872dd8bd` に載せた作図、文書モジュール、編集支援と数式の変更。
設計の判断は[文書の仕様](../../spec/yumark.md)、[文区切りの仕様](../../spec/01-lexical.md)、
[組版の設計](../design/yumark-typesetting.md)に記した。

## 一つの関数を二つの図で使う

[一つの波から花を描く](../../examples/yumark_graphics/main.yu)を開き、
`my frequency = 4` を `3` に変える。上段の花が八弁から三弁に変わり、下段の波が一周期減る。
`4` に戻すと同じ画面に戻る。下の接続図は変わらない。
[作図の手引き](../../examples/yumark_graphics/README.md)に、線・曲線・変換・アンカー・グラフの例と診断をまとめた。

- `std::mark::drawing` の `canvas` は描画命令を集める通常の effect。
  `diagram` と `plot` は同じ点、パス、ペンを使う。描画は Yulang の関数とハンドラーで構成する。
  作図用の新しい VM 命令はない。座標の有限性、命令の整合、版面と書体の検査は描画側で行う。
- 左上を原点にし、1000 が本文一字分となる。座標は `float` で合成する。
  例えば [直接埋め込む例](../../examples/yumark_graphics/direct.yu)の `pt(1000/3, 400.5)` や
  線幅 `1/4` を整数に丸めない。段落が図全体に確保する外寸だけを整数単位で切り上げる。
  拡大・回転しても線幅と文字の大きさは保つ。円弧は三次曲線で近似する。
- [文書モジュールの手引き](../../examples/yumark_packages/README.md)に既存原稿の移行表がある。
  [奇数を順に足す](../../examples/yumark_packages/notes/main.yu)では
  `theorem`、`table`、`bibliography` を明示して使う。BibTeX と TOML の文献を混ぜ、
  参照先と重複キーの診断、訂正後の復帰を調べた。
- 字下げブロックの `;` の後も同じ行または同じ深さの次の行から束縛が見える。
  `nondet::list` で `my x = std::int::div(10000 * each 1..<n, n);` の次に
  `my y = 10000 - x` を置いた原稿で、分割数 12 のとき線分 44 本を得た。
  字下げが戻る位置とコンマの境界は[構文検査](../../crates/yu-syntax/src/tests/indented_recovery.rs)で調べる。

## 編集中の確認

[言語サーバー](../../apps/yulang-lsp/README.md)を標準入出力で起動し、原稿の編集中に問い合わせた。

1. 作図例の `for` 内の `(i*15).show` にカーソルを置くと、結果が `str`、レシーバーが `int` と出る。
   `show` を消すと補完に `show` が現れ、戻すと型表示が復帰する。
2. `use std::mark::drawing::*` と `my p = pt(1000/3,400.5)` の次に `p.` と書く。
   `x` と `y` はともに `float`。描画先にだけ適用できるメソッドは候補に出ない。
3. 引数の位置では、要求される型と合うと分かった候補を上位に置く。
   推論しきれない候補も残す。レシーバーが未確定のときや、ほかに構文エラーがあるときは
   メソッドを提示できない場合がある。補完用の推論は実行する式や制約を変更しない。

## 出力の照合

同じ書体の Linux CLI、Linux と Windows の `yumark_canvas`、Chromium 上の Wasm で
花の原稿から得た PDF はバイト単位で一致した。ブラウザでは編集を戻した後の Canvas の画素も一致した。
図のラベルは印刷時とプレビューで選択できる。HTML の図の文字幅はブラウザが使う書体に依存する。

[括弧の比較](yumark-amsmath.md)では LuaLaTeX と同じ二書体で 18 式ずつの幅・高さ・深さを測った。
[BoxPlacement](../../lean/Yulang/BoxPlacement.lean) の `fence_need`、`fence_center`、
`fence_bounds` は整数で表した閾値、中心のずれ、内容と左右の括弧を収める外寸を扱う。
個々の書体の字形選択や Rust の描画結果との対応はこの証明の範囲外。

[関係記号の原稿](yumark-relations.yu)では `!=`、`<=`、`>=` と `≠`、`≤`、`≥` が
同じ MathML の演算子になる。プレビューでは以前 `unmeasured glyph ≠` で止まった。
数式の関係記号を一通り測定するようにし、両プレビューから PDF を取得した。

## 再現に使った検査

標準の三書体は[作図の手引き](../../examples/yumark_graphics/README.md)に従う。
Python の検査には pypdf が要る。リポジトリのルートから実行する。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo test -p yu-syntax --lib
cargo test -p yu-core --features pdf,syntax --test editor --test editor_members \
  --test script_blocks --test script_lists --test script_apply --test script_ranked_fields \
  --test yumark_chapters --test script_modules --test script_handlers \
  --test script_reference_annotations --example math_pdf --example yumark_canvas
cargo test -p yu-core --features pdf,syntax --test script_rows callback_routes
cargo test -p yulang-lsp
cargo build --release -p yu-core --features pdf,syntax --bin yulang \
  --example math_pdf --example yumark_canvas -p yulang-lsp --bin yulang-lsp
bin="${CARGO_TARGET_DIR:-target}/release"
python3 -B tools/census/yumark_graphics.py "$bin/examples/math_pdf"
python3 -B tools/census/yumark_packages.py "$bin/examples/math_pdf"
python3 -B tools/census/yulang_lsp.py "$bin/yulang-lsp" --formulas
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

構文検査は 1,737 件成功、手動の計測 1 件を除外。上記の対象別の Rust 検査は 326 件成功。
外部書体と LuaLaTeX が必要な比較 2 件は別に実行し、両方成功した。Lean のビルドと公理監査も実行した。
Playground の依存を用意して `npm --prefix web/playground run build` と
`npm --prefix web/playground test` を実行した。VS Code 側は同じ版の実行ファイルと書体を
`apps/vscode/dist` 相当の一時ディレクトリに置き、`node --test apps/vscode/test/native.test.mjs`
の 4 件を実行した。Windows は組版プロセスの直接起動までを確認した。
配布済みの拡張、実際の VS Code のウィンドウ、全テストの一括実行、速度比較は検査対象外。
