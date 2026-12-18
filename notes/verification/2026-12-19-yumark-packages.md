# 数式・図表の参照と標準パッケージを使う Wasm プレビュー

2026-12-19。対象は `b87e42d775` までの変更。
[方眼紙で測る二つの距離](../../examples/yumark_packages/main.yu)の親と
[子の原稿](../../examples/yumark_packages/method.yu)を使った。全3節、2ページ。
[パッケージの選び方](../plan/yumark.md#パッケージを選ぶ)も参照。

## 組版とエラーからの復帰

- 先に親から子の式、図、表を参照し、後で子の式の親番号を参照した。
  HTML と PDF で11個のリンクを照合した。HTML の参照先は8個。
  PDF は枝番号の親と先頭の行が同じ位置となり、異なる行き先は7か所。
  標準の書体で出力した HTML は 12,681 バイト、PDF は 55,092 バイトだった。
- 図を式に限定した参照に渡すと種類の不一致を報告した。図、式の親、行の宣言を
  一つずつ改名すると古い名前の使用を診断した。失敗したビルドは直前の HTML を保ち、
  原稿を戻すと元の HTML がバイト単位で復元された。
- 題に参照と行内数式を入れた版も HTML と PDF で組んだ。HTML では題内の参照の
  バイト範囲を検査した。別の著者コマンドで題だけを描くと一度登録し、本文だけなら
  登録しない。短縮形の行ラベルと見出しが衝突したときは行内の名前の範囲を診断した。
- 標準プレビューでも数式の差分、原稿位置、エラーからの復帰、古い応答の破棄、
  原稿への移動、拡大縮小を検査した。

## Wasm の起動と編集

Chromium 159.0.8154.58、Node v26.14.0、rustc 1.100.1、wasm-bindgen 0.2.130。
同じブラウザ内でネットワークを切り、ローカルの単一 HTML を開いた。表示域は
940 × 780、言語は ja-JP。各比較で予熱1組の後、先後を交替した3組の中央値と
最小値から最大値を示す。単位は ms。各列を別々に集計した。

| 条件 | コンパイル | 引数準備と VM | 組版 | Canvas 更新まで | 更新後の第2フレームまで |
|---|---:|---:|---:|---:|---:|
| 通常版で原稿を下書きから開く | 597.3 (583.1–627.0) | 30.0 (28.3–31.0) | 17.5 (16.9–19.2) | 1341.0 (1336.9–1416.6) | 1359.5 (1350.5–1438.1) |
| 同じ原稿を事前コンパイルして開く | 28.4 (26.2–30.2) | 30.4 (29.0–33.0) | 19.1 (19.1–25.2) | 777.4 (724.7–778.1) | 790.4 (746.8–801.3) |
| 数式編集後に一括実行 | 239.3 (237.6–249.5) | 9.7 (8.9–9.8) | 4.5 (3.7–5.0) | 265.8 (264.9–278.0) | 293.4 (280.7–295.3) |
| 同じ編集で差分実行 | 3.2 (3.0–3.4) | 10.2 (9.1–16.5) | 0.5 (0.4–0.6) | 17.4 (15.5–23.4) | 45.0 (44.3–45.9) |

起動は毎回別のブラウザコンテキストを作り、ナビゲーション開始から測った。
通常版の事前コンパイル対象は従来の論文である。新しい版はこの2ファイルを Wizer で
準備した。単一 HTML は順に 21,955,691 バイト、21,522,187 バイト。Wasm 本体は
30,681,768 バイト、28,166,178 バイト。原稿とスナップショットが異なるため、
サイズ差をライブラリ単体の効果とはみなせない。エディタの原稿形式と5枚のタブを保ち、
使わない3ファイルは空にした。

編集は事前コンパイル版の同じ画面で `sqrt(3^2+4^2)` を `sqrt(4^2+3^2)` に替えた。
一括ではコンパイラと段落キャッシュをリセットし、書体と既出の字形は保持する。
入力イベントから描画の完了と、その後の2回目の `requestAnimationFrame` までを測った。
起動時と編集時にそれぞれ双方の紙面の描画命令と原稿位置を全ページで比較した。
各回の取り消しも最初の紙面と原稿位置に一致した。

起動の差の大半はコンパイル時間に現れた。編集時にも再利用の効果が大きい。
第2フレームまでの30 ms 前後という目安には届いていない。VM 実行の短縮は確認できず、
今後は描画命令を渡してからフレームを待つ時間と、編集のたびに繰り返す実行を分けて調べる。
比較は同じ実装での再利用の有無を扱う。パッケージ追加前後の速度差、他のブラウザや
長い原稿での時間は測っていない。

## 再現手順

リポジトリのルートで実行する。Rust の wasm32-unknown-unknown ターゲット、
対応する wasm-bindgen、Chromium、Python の pypdf、kpsewhich から読める
STIX Two Math と原ノ味明朝 Regular・角ゴシック Medium が必要。

```sh
export CARGO_TARGET_DIR="$PWD/target/yumark-packages-check"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_BUILD_JOBS=4
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo test --locked -p yu-syntax --test quoted_documents -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters \
  --test script_incremental --test script_imports --test script_modules \
  --test script_reexports --test script_rows --test script_docs -- --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'syntax::yumark::' 'syntax::script::document::' 'syntax::script::manuscript::' --test-threads=2

cargo build --locked -p yu-core --features syntax,pdf --example math_pdf --bin yulang
binary="$CARGO_TARGET_DIR/debug/examples/math_pdf"
python3 -B tools/census/yumark_named_references.py "$binary"
python3 -B tools/census/yumark_packages.py "$binary"

npm ci --prefix web/playground
sh web/playground/scripts/build-preview.sh --precompile
sh web/playground/scripts/build-preview.sh --packages
export CHROMIUM="$(command -v chromium)"
node web/playground/scripts/check-preview.mjs "file://$CARGO_TARGET_DIR/yumark-preview.html"
node web/playground/scripts/check-preview-packages.mjs \
  "$CARGO_TARGET_DIR/yumark-packages.html" "$CARGO_TARGET_DIR/yumark-preview.html"
```

実測時は Wasm とネイティブのビルド先を分け、単一 HTML をブラウザから読める
ディレクトリにコピーした。Rust の上記対象は合計953件成功。`script_incremental` の
既定で無効な計測1件は実行していない。計測用スクリプトの起動は、原稿位置の
検査を修正する前の中断、予備比較、上表の本比較の計3回。ワークスペース全体の
テストと Lean のビルド・公理監査は未実施。
