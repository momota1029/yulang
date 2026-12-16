# Yumark の改行と改ページの同時最適化、和文の字間（2026-12-17）

対象は `78246380c`。[決定した評価順](../../spec/yumark.md#改行と改ページの同時最適化確定固定行高の選択肢)、
[探索の設計](../design/yumark-typesetting.md#改行と改ページを同時に選ぶ場合)、
[比較用の実行手順](../../examples/README.md#和文の字間と改ページを比較する)を参照。

## 改ページのために一行増やす

[最初の見本](../../examples/yumark_paper.yu)の `our doc` を次の原稿に替え、
同じ `flow_box` の描画結果を二つの設定で組んだ。

```yulang
our doc = '{朝の光が差し込むと、窓辺の猫は目を開く。

やがて小鳥が一羽、庭の木へ下りてきた。猫はじっと見ている。

鳥が飛び立つと、猫はまた目を閉じた。}
```

```json
{
  "settings": {
    "width": 204, "height": 188, "margin_x": 32, "margin_y": 50,
    "size": 14, "leading": 22, "running_title": "窓辺の猫", "folios": true,
    "japanese": true, "joint": true
  }
}
```

IPAex 明朝で本文は一行 10 字分、一ページ 4 行分になる。
`pdfinfo` と `pdftotext -layout` でページ数、文字と改行位置を確認した。

| joint | 段落ごとの行数 | ページごとの行数 | ページ数 |
| --- | --- | --- | --- |
| false | 2・3・2 | 2・3・2 | 3 |
| true | 2・4・2 | 4・4 | 2 |

中央の段落を前後に 2 行ずつ置ける。二ページ目の先頭は「猫はじっと見てい」と「る。」の
2 行になった。現在の分割条件は各ページに残す行数を制約する。段落最終行の長さに下限はなく、
横の費用にも含めないため、こうした短い行も選ばれる。追加の罰則は導入していない。

## 和文 PDF の検査

[前回の再現手順とフォント](2026-12-17-yumark-pdf.md#二ページの検査)で
[照合器](../../tools/census/yumark_pdf.py)を実行した。A5 の『十三行をどこで切るか』は
二方式とも二ページに収まった。調整後の字間で本文、柱、ページ番号、二行に分かれたリンクを
確認し、リンクを取り除いても文字と行位置が一致した。両ページを画像化して目視した。
和文と同時最適化を有効にした PDF の SHA-256 は
`54cc243e5e992e11db68e93b648e8a7768786a5152b123c3a5e3ae76f8a25603`。

字号 10 pt の個別検査では、`「あ」、` は幅 35 pt に収まり、`「あ」「い」` の後半の
開き括弧は幅 55 pt のとき本文左端から 25 pt、幅 30 pt のとき次行の左端にある。
幅 100 pt の `一二三四五六七八九ABC` では「九」のリンクは左端から 90 pt で始まる。
幅 40 pt の `あ、いABC` では二つの字間が各 1.25 pt 広がり、「い」のリンクは
22.5 pt で始まる。強制改行を置いた `あい` の「い」は 10 pt のままである。

## 検証範囲

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings` は成功。
- `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --example typeset`
  は 662 件成功。小書きのかな、長音、句読点の行頭と開き括弧の行末を避ける既存の Unicode 改行候補も検査した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
  Lean CI の実行例 13 本が成功。Yulang 105,826 宣言と SpecExamples 41 宣言を監査した。
  [新しい核](../../lean/Yulang/JointLayout.lean)の隣接条件、字間の配分、遷移列の最適性、
  解なしの定理の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲。
- `lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/LineBreaking.lean "$CARGO_TARGET_DIR/debug/examples/typeset"`
  は二段階 2,716 件と同時最適化 2,640 件で一致。さらに一時的な Python の全列挙で、
  各 1〜5 字、合計 10 字以下の和文三段落、行幅 2〜3 字、容量 2〜5 行の 720 件を検査した。
  すべての改行案と各ページの行数列について全段落との共通部分を計算し、合法な配置の最小値を求めた。
  改行位置、ページごとの行数と費用が Rust と一致した。

フォントの判定、PDF の座標、Rust の枝刈りと順位付けの全入力での正しさは未証明。
型推論の統合定理 §6 の未対応 4 項目（一般の宣言解決、role 辞書、一般の payload、
Rust の伝播とスキームの対応）は変化なし。

## 回帰と時間

release CLI で現行 examples 50 本と playground 11 本の `check --types-full` と
`run --host native --print-roots` が成功した。実行時の fixture 置換を含む
[Y2 原文](../../tools/census/raw_runs.md)の runtime は 91/128 本成功、標準出力一致 72 本、
負例の診断一致 24/28 本。examples は 29/34 本成功、標準出力一致 25 本。
[固定 610 件](../../tools/census/runs.md)は型検査成功 312、失敗 298。作業先のパスを
そろえると前回と全項目が一致し、[診断の内訳](2026-12-17-yumark-pagination.md#回帰と計測)も同じである。
実行成功 296、実行時失敗 16 で、[既存の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
と各入力で実行の成否が一致した。

`tools/census/inference_time` の release 計測を CPU 19 で行い、入力ごとに 3 回の中央値を合計した。
公開型をすべて表示できる共通の 193 件での推論は基準版 `301c0cfdf` が 52.322 ms、
今回が 44.261 ms。今回の型検査成功 312 件の推論は 144.200 ms。
正常終了して Y2 の保存値がそろう 264 件の推論は 128.757 ms、実行は 85.018 ms。
同じ入力の Y2 の保存値は build_poly が 74,224.400 ms、実行が 14,757.864 ms。
Y2 とは計測範囲が異なる。この計測に PDF 組版の時間は含まれない。
