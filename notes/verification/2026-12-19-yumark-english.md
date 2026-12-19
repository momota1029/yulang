# 英文の行分割と Playground の紙面編集

2026-12-19。基点は `94362dcb0b`。対象は実フォントの横書き、ネイティブの編集用プロセス、
Chromium 159.0.8154.58 の Playground と単一 HTML。英語の適用範囲と例外は
[仕様](../../spec/yumark.md#英語の段落とハイフネーション確定2026-12-19)に記した。

## 行末と原稿の対応

[英文の見本と手順](../../examples/yumark_english/README.md)に従い、次の検査を行った。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example yumark_canvas --example math_pdf --bin yulang
B="${CARGO_TARGET_DIR:-target}/release"
python3 -B tools/census/yumark_english.py "$B/yulang" "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_latex.py "$B/yulang"
```

Latin Modern Roman 10 bp、行幅 170 bp の 2 段落を XeLaTeX と比較した。両方とも 10 行。
段落内の 8 改行が一致し、52 個の語と断片の左端の差は最大 0.94 bp。
`compare` の `com` の後に付く記号をラスタ化して確認した。例外を指定した単語、
分割禁止時の幅超過、著者が打ったハイフンとの区別、原文のバイト範囲、選択文字列、
PDF の文字情報を検査した。行末の自動記号は文字として取り出されない。
任意の原稿での改行一致や、閲覧ソフトがコピー時に補う空白の扱いは保証しない。
標準の和文、二段組み、スライドを英語の段落で試し、通常の英語論文とともに PDF が生成された。

## 単語の字形を再利用する効果

同じ英語組版で `WordShapes` の有無を比べた。比較用の実行ファイルは
`3bb3ea732c` から `ae370c2582` の差分だけを外したもの。再利用ありは
`d4beef953e`。両者の他の差分は HTML・TeX 書き出しで、計測した経路には入らない。
座標探索の境界修正と、末尾が自然幅で収まるときの探索短縮より前の比較である。

`tools/census/yumark_editor.py` の `editor` で 2 プロセスを起動し、同じ見本の
`small triangle` と `large triangle` を往復した。初回組版と編集 1 回の予熱後に
3 組、先後を交互にして、`build` の送信から前の版を基準にした 1 ページの `view` の受信までを測定した。
各組の描画・位置の差分は同一。単位は ms、中央値の後に最小値と最大値を示す。

| 区間 | 再利用なし | 再利用あり |
| --- | --- | --- |
| 組版 | 0.35（0.33–0.35） | 0.27（0.24–0.29） |
| 編集から応答まで | 2.59（2.40–2.98） | 2.78（2.30–2.89） |

この例で組版部分は短くなった。全体の時間は幅が重なり、短縮を確認できなかった。

## 紙面の入力

[ブラウザ検査](../../web/playground/scripts/check-paper-edit.mjs)では、原稿欄の一行が紙面の
複数行になる例を使った。行をまたぐ左右、短い行から元の横位置に戻る上下、Shift 選択を確認した。
入力欄の履歴と変換はブラウザが管理する。紙面の仮表示は入力イベントで先に作り、
原稿セットへの転記、色分け、保存、Wasm の処理へ進む。確定前の IME 文字は下書きに含めない。

- 修正前の変換中だけ画面用の 14 px の書体になった。修正後は本文の原ノ味明朝 10 pt に
  表示倍率を掛けた約 9.71 px。Chromium の `Input.imeSetComposition` でひらがな、
  複数行の変換、取り消し、漢字への置換、確定、一操作の取り消しを検査した。
  変換を取り消すと原稿と描画命令、原稿位置が元に戻った。後続段落は仮表示中にも移動した。
- 紙面を一時的に動かす処理は、同一ページの一段組みで対応が取れた段落に限る。
  挿入した字の幅は Canvas で測る。複雑な回り込み、禁則、語間調整、改ページは
  Wasm の確定結果を使う。仮表示は差分描画の基準や PDF には使わない。
- 行内式と和文の関数は展開時に `revealed` が真となり、コンパイルと原稿実行がともに 0。
  保存した組版命令の該当箇所を文字列に置き換えて組み直す。閉じると元の紙面を使う。
  `defer` 等を含む場合は従来の別セッションで表示用の原稿を組むことがある。
  編集したコマンド本体は離れるまで実行しない。原稿表記を開いている間の編集、保存、
  取り消し、確定後の PDF の変化を検査した。

同じ検査の 1360 × 940 の画面で「最初」の間に一字ずつ挿入した。
「和」を予熱とし「見」「本」「中」の 3 回を計測した。ブラウザ 1 起動内で
`input` イベント受領からの差を採った。表示時刻の目安は描画要求後 2 回目の
`requestAnimationFrame`。物理ディスプレイへの転送や OS の変換候補表示を含まない。

| 到達点 | 中央値（最小–最大） |
| --- | --- |
| 仮の紙面の描画命令を発行 | 1.4 ms（1.3–1.5） |
| 仮表示の目安 | 24.3 ms（23.8–24.6） |
| 確定表示の目安 | 91.0 ms（90.6–91.5） |

確定表示には、続けて入力したときに処理をまとめるための 65 ms の待ちを含む。
短い例での観測であり、長い論文、実機の IME、Vivaldi では未計測。

## そのほかの確認

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
  `cargo check -p yu-core --target wasm32-unknown-unknown --features syntax,pdf,preview-cache --example yumark_preview --locked`。
- `cargo test --locked -p yu-core --features syntax,pdf` の対象を分けて実行した。
  ライブラリの `yumark::renderer::`、`typeset::pdf::`、`script::document::` は
  `--include-ignored` と実書体を使って 123 件。ほかに `script_rows` の `fields::` 27 件、
  `script_incremental` 18 件、`math_pdf` 62 件、`yulang` の `pptx::` 4 件、
  `yumark_chapters` 52 件、`yumark_session` 2 件が成功。所定の外部ログを使う数学の比較、
  専用の編集計測、重複する書体検査は各対象の既定の無効指定に従った。
- `tools/census/` の `yumark_place.py`、`yumark_slides.py`、`yumark_editor.py`、
  `yumark_steps.py` で配置、原稿表記、保留計算、PDF・PPTX・TeX とスライドの段階表示を確認。
- `web/playground/scripts/build-preview.sh`、Playground の TypeScript と Vite のビルド、
  `check-modes.mjs`、`check-paper-edit.mjs`、`check-slides.mjs`、`check-preview-archive.mjs`、`check-preview.mjs` で
  実際の Wasm を使用した。全 Rust テストや Lean のビルド、他のブラウザの検査は行っていない。

## TeX の差し戻し

[手元の控えと差分の設計](../design/2026-12-19-yumark-returned-latex.md)に先立ち、
`36394f9bb5` の試作パッチを一時コピーの新しい書き手に合わせた。
見本の出力は旧版と新版で 1,406 バイトすべてが一致した。試作の単独 18 例と
10 件を同時に戻す検査も通った。英文の別の 4 段落では装飾のない 2 件は反映された。
`Yu\-Mark`、`\mbox{Yulang}` と同じ段落の別の語を修正した 2 件は手動扱いになった。
書き手が生成した範囲だけを区別する動機である。控えの保存と統合は設計段階にある。
