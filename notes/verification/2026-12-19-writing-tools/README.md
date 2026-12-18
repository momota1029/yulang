# 論文の組版、編集支援と速度の検証

[計画とユーザー決定](../../plan/2026-12-19-writing-tools.md)。
開始時点は `ff0fc73e21`。文献の受け手は `34d666328b`、ホストは
`e90e656589`、書誌と作例は `1de04b7f90`。Wasm の出力は `02b7a60c33`、
画面と Playground は `29a217c099`、`10606717ae`。
[コンパイルと VM の計測](speed.md)には比較用のプローブ、入力、全標本と未解決の差を記した。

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
sh web/playground/scripts/build-preview.sh --packages
node web/playground/scripts/check-preview-labels.mjs "${CARGO_TARGET_DIR:-target}/yumark-packages.html"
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

`fbfeeb49fd` では見本の書式、独自の読み手、読み取りを差し替える handler の
コードをそのまま検査した。オフラインでも BibTeX 版と TOML 版の PDF が一致し、
添付していない `virtual.bib` に handler が応答すると「[1] 規則」「[2] 検算」と表示された。
Chromium から保存した論文の二ページと文献見本の一ページを
`mutool draw -r 82 -o page-%d.png manuscript.pdf` で画像にして目視し、
目次、脚注、番号付き数式、定理、表、図、文献とページ番号を確認した。
本番ビルドの遅延読み込み対象のうち、組版 Wasm と三書体は計 44,954,257 バイト
（圧縮前）。配信経路上の転送量や実機での起動時間は未計測。

## 言語サーバーと色分け

`35de818540` と `250e2e53c3` の解析を、stdio の [yulang-lsp](../../../apps/yulang-lsp/README.md)
と [Playground](../../../web/playground/README.md) で共用する。通常のコンパイル結果を
観察し、構文木上の宣言と元の位置を対応させる。解析だけでは VM やホストの
操作を呼び出さず、核の値、型、効果を追加しない。Yumark のプレビューの色分けは
`0faf54d751` で開いたタブの構文とローカル宣言の解析に限った。

```sh
cargo test --locked -p yu-core --features syntax,pdf --test editor -- --test-threads=1
cargo test --locked -p yulang-lsp
cargo build --locked -p yulang-lsp
python3 -B tools/census/yulang_lsp.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp"
python3 -B tools/census/yulang_nvim.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp"
cargo test --locked -p yu-core --features syntax,pdf --test script_reexports --test script_modules -- --test-threads=2
```

解析 4 件、UTF-16 変換 1 件と実プロセスの検査が成功。日本語と 🦋 を含む CRLF の
入力で部分編集、診断と回復、定義への移動、型表示、補完、意味に応じた色分け、
版の逆転と終了を検査した。`examples/yumark_packages/main.yu` の前方参照から
`method.yu` の式へ移動できた。子の修正による診断の解除と、開いた子の定義を
移したあとの親からのジャンプを検査した（`d408360a44`）。
Chromium でもエディターへの入力、F12、Ctrl+Space、診断からの回復を検査し、
Yumark では地の文の my と use が予約語扱いされないことを確認した。

[Neovim の操作](../../../tools/census/yulang_nvim.py)は Neovim 0.11.6 と pynvim で確認した。
設定とプラグインを外して実プロセスをヘッドレスで開き、型エラーの編集と undo、
補完メニューの確定、ホバー、意味による色分け、日本語と補助平面文字を含む CRLF の
保存を検査した。実原稿では `\method::walk;` を `\method::w;` に短縮して補完し、
和文を含む行全体が一致すること、同じ位置から子の式へ移動できることを確認した。

修飾名の補完要求を受けたときだけ、末尾に仮の識別子を挿入した原稿をリンクする。
候補は仕様 2.2–4 の値の可視性を判定する通常の名前解決から得る。
仮の木で型推論や実行は行わず、診断や定義位置には元の版を使う。核の項は変わらない。
再公開の検査 10 件とモジュールの検査 52 件が成功し、Chromium のコード欄でも
空の末尾と入力途中の末尾から補完できた。

ブラウザの Yumark 欄では、[通常のサイトとオフライン共通の操作](../../../web/playground/scripts/check-inspection.mjs)
で `experiment.yu` の定義の前に和文と 🦋 の一行を挿入した。
`method.yu` から `experiment::res` を補完し、未保存の定義の位置へ移れた。
[数式の検査](../../../web/playground/scripts/check-preview-labels.mjs)では
`\method::w;` と、すでに `walk` があるときの `w` の直後から補完した。
いずれも前後の本文が一致し、F12 で `method.yu` の `$$:walk` の名前全体を選択できた。
版・タブ・選択範囲が変われば応答を捨てる。明示した操作のときだけ開いている
原稿のテキストを Worker に送り、名前と位置を調べる。資料の読み出しや原稿の実行は行わない。
修飾名の補完は編集中のファイルを入口とし、定義への移動は親原稿を入口とする。

標準 LSP は保存済みの子を親の解析に使う。編集中で内容が異なる子への移動を抑止し、
子を保存した時点で読み込み元を再解析する。未保存の子を親に反映した一括解析、
複数の診断の同時収集、標準ライブラリを含む補完、他の GUI エディターとの接続は
未検証。構文エラーからの回復時は型や定義が得られない場合がある。

## 実行系と共通の検査

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  recursive::branch::compile:: recursive::branch::infer:: recursive::branch::vm:: \
  syntax::script::document:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test script_rows -- --test-threads=2
cargo check --locked -p yu-core --no-default-features
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
```

上のライブラリ検査 70 件、モジュール 52 件、行推論 805 件とビルド検査が成功した。
同じ原稿セット内で埋め込み先だけを変更する場合、リストの値を添字と同じ場所に
書く場合、範囲外の読み取りと木構造への退避を含む。全テスト、Lean と公理の監査は
この作業では実行していない。
