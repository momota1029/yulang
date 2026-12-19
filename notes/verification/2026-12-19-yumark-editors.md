# Yumark の編集と組版プレビュー

2026-12-19。[和文原稿](../../examples/yumark_article/main.yu)と、その章を使用した。
VS Code では [拡張の手順](../../apps/vscode/README.md)で親を開き、章を編集する。
組版と描画の分担、保存前の編集、失敗からの回復を検査した。所要時間の比較は含めない。

## 組版と表示の境界

- [共通の組版処理](../../crates/yu-core/examples/math_pdf/proof.rs)が入力集合をコンパイルし、
  文献の処理、遅延した箱の解決、改行と改ページを行う。既存の核の計算とハンドラは変更していない。
  ホストは引数と原稿集合内の資料を与え、出力をメモリに集める。ファイル操作、時計、ネットワークは提供しない。
- [ネイティブプロセス](../../crates/yu-core/examples/math_pdf/editor.rs)は変更・削除したファイルを受け取る。
  入力は失敗した編集も含めて更新する。紙面は直近の成功とその一つ前を持つ。
  表示中の範囲とその前後を描画し、基準の版と範囲を利用できる場合は各ページの描画命令と
  原稿位置の差分を送る。字形の輪郭は既送分を除く。PDF のバイト列は明示的な保存時だけ生成する。
- [拡張](../../apps/vscode/src/preview.mjs)は古い応答を表示せず、エラー時には前の紙面を残す。
  新しい成功まで書き出しと紙面からの移動を止める。文字位置は LF にそろえた UTF-8 バイト位置と
  VS Code の UTF-16 列との間で変換する。自動生成した飾りなどに原稿位置がないことがある。
- [言語サーバー](../../apps/yulang-lsp/README.md)は親と子の両方を開くと親の文脈で章を診断する。
  保存前の変更を含めて検査し、親を閉じると単体の検査に戻る。通常のモジュールの探索規則は維持した。

## 再現と結果

リポジトリ直下で実行する。言語サーバーのパスは標準のビルド先を示す。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yulang-lsp
cargo test --locked -p yu-core --features syntax,pdf --example yumark_canvas --example math_pdf
npm ci --prefix apps/vscode
npm --prefix apps/vscode run package
npm --prefix apps/vscode test
python3 -B tools/census/yulang_lsp.py target/release/yulang-lsp --formulas
```

- Linux x64 の VS Code で VSIX を一時プロファイルに入れ、収録した拡張を読み込んだ。
  初期表示は2ページ。目次から2ページ目に移動し、PDF 保存で A4 の2ページを得た。
  章の「一ページの容量」の前に「未保存の追記。」を挿入して画像の更新を確認した。
  未定義のコマンドで診断が1件出て、前の紙面が残り、保存が無効になった。
  取り消した後、強調した文字を Alt とともにクリックすると同じ章の6行目の対応する文字が選択された。
- Windows x64 版は GNU ターゲットでビルドした。実際の Windows 上で VSIX 内の
  プロセスを使い、言語サーバーの初期化と未定義名の診断、上記の Node テストを検査した。
  Windows の VS Code 本体と macOS 版は未検査。
- [Zed 拡張](https://github.com/momota1029/yulang-zed)のローカル版 0.0.15 を
  wasm32-wasip2 向けにビルドした。Linux x64 の Zed の一時プロファイルで
  `yulang-lsp` が引数なしで起動した。未定義名の行に赤線が付き、行を削除すると診断が消えた。
  Zed 側の範囲は言語機能と色分けまで。

## VS Code 0.3.1 の拡張 ID と言語 ID

[公開名の重複と決定](../plan/2026-12-19-writing-tools.md)を受け、`name` と VS Code の
言語 ID を `yulang-yumark` に変更した。エディタの登録と配布物の変更で、言語処理の核、
`.yu`、`yulang-lsp`、`yumark.preview` などのコマンド名は維持した。
[設定の移行例](../../apps/vscode/README.md#moving-from-the-020-or-030-vsix)は VSIX にも含める。

次の手順は Linux x64 での検査例。上のビルド後、[preview.3 の VSIX](https://github.com/momota1029/yulang/releases/tag/v0.2.0-preview.3)
を `old` の位置に置く。普段の拡張に触れないよう、検査ごとに空のディレクトリを使う。

```sh
profile=$(mktemp -d)
check_editor() {
  code --user-data-dir "$profile/data" --extensions-dir "$profile/extensions" "$@"
}
old=./yulang-linux-x64-0.3.0.vsix
new=apps/vscode/yulang-yumark-linux-x64-0.3.1.vsix
python3 -B scripts/vsix-smoke.py "$new"
check_editor --install-extension "$old"
check_editor --uninstall-extension momota1029.yulang
check_editor --install-extension "$new"
check_editor --list-extensions --show-versions
check_editor examples/yumark_paths
```

- Linux x64 の VS Code 1.151.0 で旧版から新版、旧版への切り戻し、もう一度新版という順に検査した。
  拡張一覧と実行中の拡張で `momota1029.yulang-yumark@0.3.1` を確認した。
  `vsix-smoke.py` は VSIX と `package.json` の照合を行い、旧 ID の配布物を拒否する。
- 自動判定と `files.associations` の指定の双方で `.yu` が新 ID で開いた。
  `[yulang-yumark]` の `editor.tabSize` を 3 にして文書の設定を照合した。
  もう一つの拡張の言語登録だけをテスト用に再現した場合も、`my id x = x` に対する呼び出しの
  ホバーが `yulang` への切り替えで消え、新 ID に戻すと再び現れた。別作者の拡張本体は使用していない。
- 格子路の原稿で二ページを描画し、PDF を保存した。未保存の `census.yu` の編集、未定義名の診断と
  取り消し、Alt とクリックによる章への移動、`refs.bib` の年の変更がプレビューに反映された。
  初回の PDF は同じ原稿をネイティブの `math_pdf` で組んだものとバイト単位で一致した。

## Playground と単体 HTML

```sh
npm ci --prefix web/playground
npm --prefix web/playground run build
npm --prefix web/playground test
sh web/playground/scripts/build-preview.sh --precompile
node web/playground/scripts/check-preview.mjs "file://$PWD/target/yumark-preview.html"
node web/playground/scripts/check-preview-archive.mjs target/yumark-preview.html
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/yumark_browser_pdf.py target/release/examples/math_pdf target/yumark-preview.html
```

ブラウザの検査は環境変数 `CHROMIUM` に実行ファイルを指定した。オフラインの編集、保存・復元、
参照の移動、PDF のページ・リンク・文字のネイティブ版との一致を確認した。

Windows の Vivaldi 8.2.4133.96 は独立したヘッドレス環境で同じ HTML を開いた。
字形を置換するスタイルを一つずつ追加し、和欧混植の行の右側にある表示文字をクリックした。
`selectionStart` の期待値は64。利用者固有の設定や拡張機能は読み込んでいない。

| 上書き | 変更前 | 変更後 |
| --- | ---: | ---: |
| 入力欄を Yu Gothic、字間を 1 px | 61 | 64 |
| 表示側の pre と span を Meiryo | 65 | 64 |
| 入力欄を Consolas | 64 | 64 |

選択済みのファイル名にポインターを置いたとき、ライト配色の文字色と背景色は変更前には
同じ RGB (32, 92, 109) だった。変更後は文字色が白になった。両配色の検査は
[モード切り替えテスト](../../web/playground/scripts/check-modes.mjs)に含めた。
