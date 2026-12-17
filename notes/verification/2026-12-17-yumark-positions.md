# Yumark の原稿と紙面の往復（2026-12-17）

対象は `cd0f6393f` と[ローカルプレビュー](../../tools/yumark_preview.py)。
[試作の範囲](../design/yumark-typesetting.md#原稿と紙面の位置対応試作2026-12-17)に従い、
ブロック引用が一つで、元の段落を一対一で順に出す描画に限定した。
末尾の `---` の案は未採用。文法と doc コメントの扱いは変更していない。

## 見本の作り方

リポジトリのルートで実行する。フォントは IPAex 明朝を使う。
プレビューは Python 3、pypdf、MuPDF の `mutool` を使い、紙面画像と原稿の抜粋を
一つの HTML に保存する。HTML を共有する場合は、対応範囲の間にある原文も含まれることに注意する。

```sh
set -eu
out=${CARGO_TARGET_DIR:-target}
font=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
cargo build --locked -p yu-core --release --features syntax --bin yulang
cargo build --locked -p yu-core --features syntax,pdf --example typeset
for name in window paper; do
    src=examples/yumark_$name
    "$out/release/yulang" run --host native "$src.yu" > "$out/$name.flow"
    "$out/debug/examples/typeset" --pdf "$font" "$src.json" "$out/$name.pdf" \
        --ordered-map "$src.yu" < "$out/$name.flow" > "$out/$name.json"
    python3 -B tools/yumark_preview.py "$src.yu" "$out/$name.json" "$out/$name.pdf" > "$out/$name.html"
done
python3 -B tools/census/yumark_positions.py "$out/release/yulang" "$out/debug/examples/typeset" \
    "$font" /usr/share/fonts/truetype/dejavu/DejaVuSans.ttf
```

`window.html` を開いて 2 頁目の本文先頭の「た」を選ぶと、原稿の 72 行目に戻る。
68 行目の `\heading1;` を選ぶと、見出しの「窓辺の猫」の 4 字全体が光る。
`paper.html` の計算結果を含む箇所は「段落全体」と表示する。行番号とページは表示時に 1 を足す。

## 検算

- [PDF との照合](../../tools/census/yumark_positions.py)で『窓辺の猫』の 2 ページ分、
  75 クラスタの出所と描画位置を検査した。MuPDF の各文字の x 座標と左端との差は 0.01 pt 未満で、
  基線は各領域内にある。対応表の有無で PDF がバイト単位で一致した。
  DejaVu Sans の `office` の `ffi` は一つの範囲を持ち、行末の半角空白と CRLF は表に現れない。
  文字数を保った本文の改変、段落数の不一致はどちらも出力前に拒否された。
- Chromium のローカル検査で各原稿範囲と対応する紙面のボタンを順にクリックし、
  『窓辺の猫』69 範囲、論文の見本 722 範囲で相互の強調を確認した。
  混在段落を一括で示す限界があり、任意の描画辞書の出力を復元する機能はない。
- `lean/` の `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
  CI の実行例 13 本が成功した。Yulang 106,000 宣言、SpecExamples 41 宣言の公理監査を通過。
  [SourceMap](../../lean/Yulang/SourceMap.lean)の `exact` は `propext`、`Classical.choice`、
  `Quot.sound`、`reciprocal` は `propext`、`Quot.sound` に依存する。
  [前回](2026-12-17-yumark-weighted.md#検査内容)と同じ Lean と Rust の比較で
  二段階 2,716 件、同時 2,640 件、重み付き 720 件が一致した。
  §6 の未対応項目は一般の宣言解決、role 辞書、一般の payload、Rust の伝播とスキームの対応の 4 件で変わらない。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  PDF 回帰検査、`cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings` が成功。
  `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --example typeset`
  は 665 件、`cargo test --locked -p yu-core --lib typeset::policy` は 1 件成功。
  追加で Clippy の対象を `syntax,pdf` に広げると、既存の `vm/handlers.rs`、`computation/chains.rs`、
  `source/handler.rs`、`surface/edit.rs` に計 5 件の警告があり、`-D warnings` では失敗した。
  通常の Clippy は同じ 5 件の警告で完了した。

## 回帰と計測

現行 examples 51 本と playground 11 本は型検査と実行に成功。
[Y2 原文](../../tools/census/raw_runs.md)は runtime 91/128 本成功、標準出力一致 72 本、
負例の診断一致 24/28 本。examples 29/34 本成功、標準出力一致 25 本。
[固定 610 件](../../tools/census/runs.md)の型検査は成功 312、失敗 298。
作業先のパスをそろえた結果は前回と同じで、[失敗の内訳](2026-12-17-yumark-pagination.md#回帰と計測)に変更はない。
実行は成功 296、実行時失敗 16 で、[過去の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)から各入力の成否に変化はない。

`tools/census/inference_time` の release 計測は CPU 19 で入力ごとに 3 回の中央値を合計した。
公開型を表示できた共通 193 件の推論は基準版 `301c0cfdf` が 52.824 ms、今回が 44.207 ms。
今回の型検査成功 312 件で 142.386 ms。正常終了して Y2 の保存値もある 264 件で
推論 126.336 ms、実行 82.327 ms。同じ入力で Y2 の保存値は build_poly が 74,224.400 ms、
実行が 14,757.864 ms。Y2 とは計測範囲が異なる。位置表の作成と組版はこの時間に含まれない。
