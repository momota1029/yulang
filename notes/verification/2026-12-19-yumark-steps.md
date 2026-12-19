# スライドを送るときの位置と再編集

2026-12-19。Linux 上の `work/yumark-deck` で確認した。
[仕様](../../spec/yumark.md#発表スライド確定2026-12-19)、
[日英の見本](../../examples/yumark_steps/README.md)、
[原稿の再利用条件](../design/yumark-typesetting.md)を参照。

## どの番号を使うか

`\pause()` は本文の区切りを一つ作る。段落ごとに最初に現れる段階を持ち、
行分割と `defer` には全段階を含むスライドを渡す。各段階を描くときは既存の行のうち
その段階までの分を使う。後の段階の `\place` も初めから本文を回り込ませる。
段階が増えると、描いたページと原稿位置の記憶量は表示される内容の総量に応じて増える。

- `Frame.count` と原稿位置の `page` は段階別の出力を数える。`Frame.slides` の各項目は
  題名と、同じスライドに属するページの半開区間 `first..end` を持つ。添字は 0 始まり。
  通常の原稿では JSON に `slides` を含めない。
- 内部リンクは参照先が初めて現れるページに移る。配置枠の編集は選んだページの枠から
  原稿中の一つの枠を引き、仮移動を同じ枠が見える全段階に適用する。
- beamer は全矩形を先に確保し、後続の段落と配置枠を `\only<2->{…}` などで追加する。
  TeX の改行位置や書体はネイティブ版と異なる場合がある。任意の `defer` は TeX に変換できない。
- Playground は同一スライド内で最大 3 段階をまとめて受け取る。未表示の canvas の
  原稿位置はカーソル描画から除く。別の範囲の取得中は直前の紙面への入力を止める。

## 編集時の比較

判断したい点は、題名と本文を持つ呼び出しの構文木を比較する費用を含めて、
地の文だけの編集でコンパイルを省く効果が残るか。単位は ms。各比較は予熱後に
先後を交互にして 3 組を測った。表は中央値と最小値から最大値。

| 計測区間 | 比較対象 | 変更後 |
| --- | ---: | ---: |
| ネイティブ、編集を送ってから先頭ページの差分応答まで | 314.34（290.15–529.34） | 11.42（11.22–19.97） |
| うちエンジンが報告したコンパイル時間 | 303.30（277.78–517.73） | 0.30（0.27–0.31） |
| Chromium、編集の処理開始から描画後のフレームまで | 480.7（435.3–500.1） | 41.5（34.7–47.9） |

ネイティブは `a87e813c05` と今回の release ビルドの `yumark_canvas` を一つずつ起動し、
[既存の二枚](../../examples/yumark_slides/main.yu)を使った。各プロセスに
[JSON 行](../../tools/census/yumark_editor.py)の `build` と `view`（`first=0, end=1`、
初回以外は直前の版を `base` に指定）を続けて送った。初回の次に「どんな曲線」を
「どの様な曲線」にして予熱し、以後は両表記を交互に入れた。
両版の `view` 応答全体は 5 回とも一致した。計測した 3 組とも旧版は再コンパイルし、
新版はコードを再利用した。fuzukue の入力待ちや描画時間は含まない。

ブラウザは Chromium 159.0.8154.58 で、今回の同じ Wasm のコンパイル結果を毎回破棄する場合と
保持する場合を比較した。`yumark-steps.html` の日本語の見本で「同じ時刻」を「同じ時間」に
替え、次の試行の前に元に戻した。各回とも三段階の描画命令と原稿位置が一致した。
`painted` は canvas 更新後の 2 回目の `requestAnimationFrame` で通知する。
初回ロード、実際のモニタ表示、他の端末での遅延はこの値からは分からない。

## 検査

`YUMARK_FONTS` に書体のあるディレクトリ、`CHROMIUM` に Chromium を指定した。
以下の `target` は検査用の `CARGO_TARGET_DIR` に読み替える。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check -p yu-core --target wasm32-unknown-unknown --features syntax,pdf,preview-cache --example yumark_preview --locked
cargo build --release --locked -p yu-core --features syntax,pdf --example yumark_canvas --example math_pdf --bin yulang
python3 -B tools/census/yumark_steps.py target/release/yulang target/release/examples/yumark_canvas
python3 -B tools/census/yumark_slides.py target/release/yulang target/release/examples/yumark_canvas
python3 -B tools/census/yumark_place.py target/release/examples/yumark_canvas
python3 -B tools/census/yumark_editor.py target/release/examples/yumark_canvas
sh web/playground/scripts/build-preview.sh --steps
node web/playground/scripts/check-slides.mjs target/yumark-steps.html --measure
sh web/playground/scripts/build-preview.sh
node web/playground/scripts/check-slides.mjs target/yumark-preview.html
node web/playground/scripts/check-paper-edit.mjs target/yumark-preview.html
node web/playground/scripts/check-preview.mjs "file://$PWD/target/yumark-preview.html"
npm run build --prefix web/playground
(cd web/playground && node scripts/check-modes.mjs)
```

- `syntax,pdf` の対象検査はライブラリ 103、`script_rows` の fields 27、
  `script_incremental` 18（別目的の計測 1 件は除外）、beamer 6、PPTX 4、
  `yumark_chapters` 50、`yumark_session` 2 件が成功した。
- PDF の文字と座標、PPTX 内の XML、beamer から組んだ PDF、エディタの原稿位置で、
  3 段階と 1 段階の表示順と既出の文字の位置を照合した。
  エディタでは同じ枠が複数ページに現れるときの移動と、正本 PDF の保持も確認した。
  先頭・末尾・連続・配置枠内の区切りは診断し、直前の PDF と TeX ファイルを保持した。
  日英の見本はそれぞれ XeLaTeX、pdfLaTeX で 2 回組み、いずれも 4 ページになった。
  PowerPoint アプリと Windows 実機は検査していない。
- 単一 HTML ではオフラインで一覧選択、進む・戻る、4 段階目への移動、段階の削除、
  原稿位置、言語切替、PDF、論文への復帰を検査した。`--measure` は速度を比較する場合だけ付ける。
- Playground 本体の配布用ビルドでも、Yulang のタブを経由して一覧と表示段階が残ること、
  題名で移動した後の PDF ダウンロードを確認した。
- 核には既存の関数と文書の実行を使う。固定部と入力の対応は `ManuscriptEdits.rebind_files` の
  前提であり、構文木からの抽出や段階別の描画の正しさを Lean で証明したものではない。
