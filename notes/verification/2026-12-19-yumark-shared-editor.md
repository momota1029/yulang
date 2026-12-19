# 紙面編集の共通化とプロトコル v1 の検査

2026-12-19。Linux、Chromium 159.0.8154.58。公開先の先端 `95479ed580` に変更を載せた後の記録。
[画面と組版の分担](../design/2026-12-19-yumark-editor.md) と
[通信の契約](../design/2026-12-19-yumark-editor-protocol.md) を参照。

## 再現手順

`YUMARK_FONTS` に原ノ味明朝・角ゴシック、Latin Modern Math のディレクトリを、
`CHROMIUM` にブラウザを指定した。Cargo の作業先は別々のディレクトリに分けた。
以下はリポジトリのルートから実行する。Rust は `cargo fmt --check`、
`cargo xtask check-graph`、`cargo check --workspace --locked` と
`cargo check -p yu-core --target wasm32-unknown-unknown --features syntax,pdf,preview-cache --example yumark_preview --locked` を通過。

| 対象 | 検査結果 |
| --- | --- |
| `cargo test --locked -p yumark-editor -p yumark-editor-wasm -p xtask` | 編集用 Rust 18 件、xtask 5 件成功。Wasm の接続はブラウザで検査 |
| `yu-core --features syntax,pdf` の `--example yumark_canvas` | 2 件成功。機能の判定、原稿の版と要求番号を整数のまま往復 |
| 同じ設定のライブラリの `yumark::renderer::`、`typeset::pdf::`、`script::document::` | 123 件成功。リストの書体を指定し、無視される検査も含めた |
| `script_rows` の fields・callback_routes・console、`script_incremental` | 68 件と 18 件成功。対比較の計測 1 件は除外 |
| `--example math_pdf`、`--bin yulang -- pptx::` | 62 件と 4 件成功。外部の数式寸法比較 2 件とライブラリでも走るリスト検査 1 件を除外 |
| `--test yumark_session --test yumark_chapters -- --include-ignored` | 2 件と 52 件成功 |

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example yumark_canvas --example math_pdf --bin yulang
B="${CARGO_TARGET_DIR:-target}/release"
python3 -B tools/census/yumark_place.py "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_slides.py "$B/yulang" "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_editor.py "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_steps.py "$B/yulang" "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_english.py "$B/yulang" "$B/examples/yumark_canvas"
```

旧形式と v1 の接続、更新後の古い仮表示の拒否、未保存の章と文献、式の展開、defer、
配置、各段階と論理ページ数、PDF・TeX・PPTX・beamer、分綴と選択範囲の検査が通った。
VS Code は `apps/vscode/dist` に上記の実行ファイルと書体を配置して
`npm test --prefix apps/vscode` の 4 件を実行した。拡張の配布は対象外。

```sh
sh web/playground/scripts/build-preview.sh
u="${CARGO_TARGET_DIR:-target}/yumark-preview.html"
node web/playground/scripts/check-paper-edit.mjs "$u"
node web/playground/scripts/check-paper-commands.mjs "$u"
node web/playground/scripts/check-slides.mjs "$u"
node web/playground/scripts/check-preview.mjs "file://$(realpath "$u")"
node web/playground/scripts/check-preview-archive.mjs "$u"
npm run build --prefix web/playground
npm test --prefix web/playground
node web/playground/scripts/check-paper-edit.mjs web/playground/dist/yumark
```

単一 HTML と配布用の HTTP 版で紙面入力とスライドを検査した。HTTP のスライド検査には
`check-slides.mjs` にローカルサーバーの `/yumark/index.html` の URL を渡した。
和文の見本で章に「ここでは、」と挿入しても、同じ紙面の親原稿 360 件と隣の章 542 件の
ファイル別の原稿範囲と順序はすべて一致した。取り消し後に原稿と対応表全体が復帰した。
スライドでは図の表示前と表示後に和文を続けて 2 回入力し、確定表示前に 2 回の更新があり、
図の場所を避けて後続の行も動くことを検査した。

## 一文字入力の所要時間

画面側と Wasm 間の変換と画像の複写が 1 フレームの時間を使い切るかを調べた。
同一の Chromium の別ページに共通化前の単一 HTML と今回のものを開き、
`check-paper-edit.mjs` の短い二段落で「最初」の一文字目の後ろに挿入した。
「和」で各版を一度予熱し、「見」「本」「中」を版の順を交互にして 3 組測定した。
単位は ms、中央値と最小–最大。組版確定には 65 ms の入力待ちを含む。

| input イベントからの経過 | 共通化前 | 共通化後 |
| --- | ---: | ---: |
| 仮表示の描画命令発行まで | 1.8 (1.4–2.0) | 6.1 (3.9–7.4) |
| その後の requestAnimationFrame 2 回目まで | 29.7 (29.0–30.2) | 29.7 (27.2–30.1) |
| 組版結果の描画命令発行まで | 96.6 (95.9–97.1) | 96.5 (93.9–96.9) |

この入力で同期処理の時間は増えた。描画機会までと確定までの差は判別できない。
描画機会は画面の実表示時刻と一致する保証がない。章が多い場合や他の端末の速度は未測定。
次の調査では表示範囲の対応表の転送と確定画像の保存・復元を分けて測る。

## 見出し・式・図表の原稿表記

上の計測後に追加した操作を Chromium 159 の単一 HTML と配布用ビルドで検査した。
見出し、番号付きの別行式、証明の内側の参照と式、キャプション付きの図をクリックし、
原稿表記、カーソル、コンパイルと実行がともに 0 であることを調べた。
前後の文字から左右キーで証明の内側の参照に入った。図の直後で Backspace を
一度押しても原稿は変化せず、二度目で閉じ括弧が消えた。Escape で離れて初めて
診断が出て、取り消すと原稿と位置の対応が全件復帰した。

複数行の式に文字を加え、即時の仮表示と組版後の両方で、区切りを含む 4 行それぞれの
両端の中点が版面中央から 0.1 pt 未満にあることを検査した。未変更の式や引用を開いた
状態から書き出した PDF は開く前とバイト単位で一致した。
日英の見本の短縮表記への移行では、どちらも 2 ページのまま、リンクは和文 22 件、
英文 19 件。和文の対応表は図表の題の 30 字と内側の 2 呼び出しが加わり、
配置 1272 件に対し 1663 件になった。
