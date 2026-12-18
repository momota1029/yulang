# 書誌、ブラウザでの編集と PDF の照合

[計画とユーザー決定](../../plan/2026-12-19-writing-tools.md)。
開始時点は `ff0fc73e21`。文献の受け手は `34d666328b`、ホストは
`e90e656589`、書誌と作例は `1de04b7f90`。Wasm の出力は `02b7a60c33`、
画面と Playground は `29a217c099`、`10606717ae`。

## 書誌と組版

```sh
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --lib primitive::references
cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters -- --test-threads=2
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
binary="${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf"
python3 -B tools/census/yumark_bibliography.py "$binary" \
  /usr/share/fonts/opentype/asana-math/Asana-Math.otf \
  /usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf \
  /usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
python3 -B tools/census/yumark_sources.py "$binary"
```

受け手の変更時に script_rows 805 件、書誌の実装後に読み取り 3 件と章の検査 35 件が成功。
[入力例](../../../examples/yumark_sources/)で BibTeX と TOML の標準表示、自作書式、
空文字と欠落、独自形式の読み手を比較した。複数章の原稿では既存の文字列、図表、
脚注、式、ページとリンク先、原稿位置を検査した。書誌だけの変更を反映した PDF と
原稿位置が新規実行と一致した。ファイルの削除、構文エラー、二重登録、引用先の欠落で
直前の成功した PDF と HTML が保たれ、修復後は元の出力に戻った。

核では書誌の変換は文字列二つから不変な文字列リストを作る標準ライブラリ内部の
決定的な演算である。入出力は `resource` の操作が担う。書式関数はレコードの
省略可能な項目と既定値を使い、従来の引用順の計算にキーと表示文を渡す。
書誌デコーダや PDF のバイト列についての Lean 証明は追加していない。
BibTeX の略記と親参照の展開は深さ 32、合わせて 100 万項目を上限とした。
外部形式の全方言や任意の TeX マクロへの対応は検証範囲外。

## Playground と PDF

[ビルドの準備](../../../web/playground/README.md)に加えて Python の pypdf と mutool を使う。

```sh
export CHROMIUM="$(command -v chromium)"
npm ci --prefix web/playground
npm --prefix web/playground run build
npm --prefix web/playground test
sh web/playground/scripts/build-preview.sh --precompile
html="$(realpath "${CARGO_TARGET_DIR:-target}/yumark-preview.html")"
node web/playground/scripts/check-preview.mjs "file://$html"
node web/playground/scripts/check-preview-archive.mjs "$html"
python3 -B tools/census/yumark_browser_pdf.py "$binary" "$html"
```

Chromium 159.0.8154.58 で通常の実行例 26 件と検索、言語変更、停止、再実行を検査。
本番用の出力をループバックで開き、モードの選択前は組版用のリクエストがなく、
選択後に Wasm 一つと書体三つを読み込むことを検査した。
両方の入力がタブ切替後にも残り、幅 390 px と 1400 px で操作できた。

オフラインの単一 HTML でも章の移動、差分、エラーからの復帰、保存と読込みを検査した。
表示を確定した版の全ページを保持し、PDF はその版の描画命令からボタンを押したときに
生成する。二つの原稿で Chromium から保存した PDF はネイティブの PDF とバイト単位で一致。
文献だけの編集では内容が変化し、下書きを再読込みすると編集後の PDF と一致した。
PDF の URL とダウンロードを検査した。ブラウザ内蔵ビューアの画素比較、他ブラウザ、
GitHub Pages 上の公開、長い文書で増える保持メモリの測定は行っていない。
