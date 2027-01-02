# 論文の執筆から公開まで

Status: Draft

2026-12-19 のユーザー目標。実原稿を編集し、引用を直し、埋め込んだ数式と図表を
確かめて、同じ内容を PDF で渡せることを四つの作業の共通の検査にする。
基準は `ff0fc73e21`。[組版の計画](yumark.md)と[実行系の引き継ぎ](../handoff/2026-12-18-yumark-vm.md)を参照。

## 検査する原稿

[複数章の論文](../../examples/yumark_article/main.yu)で脚注、図表、定理、複数章からの引用と
改ページを検査する。[方眼紙の論文](../../examples/yumark_packages/main.yu)では
`std::mark` の数式・図表の参照、章をまたぐ定義と原稿位置を検査する。
章の途中で数式を直し、文献を変更し、エラーを発生させて元に戻す。
ネイティブの一括実行を基準に、編集中の結果と保存し直した原稿からの結果を比較する。

## 2026-12-19 のユーザー決定

- BibTeX の `.bib` を直接読み、著者、年、誌名、巻、号、ページ、DOI などを Yulang の
  値として使う。文献の書式も Yulang で記述する。
- Playground 内に Yumark モードを設け、選んだときに組版エンジンと書体を読み込む。
  PDF はブラウザ内で生成・表示・保存する。Playground のタブは縦に並べる。
- 標準 LSP で診断、定義への移動、型表示、補完、意味に応じた色分けを提供する。
  解析結果は Playground の編集にも使う。

## 到達条件と再現手順

[検証手順と結果](../verification/2026-12-19-writing-tools/README.md)と
[速度の比較](../verification/2026-12-19-writing-tools/speed.md)を参照。

| 項目 | 現在の入口 | 確かめること |
|---|---|---|
| 組版と文献 | [文書テンプレート](../../spec/yumark.md#章節の採番と文献引用確定文書テンプレート)、[文献解決](../../crates/yu-core/examples/math_pdf/bibliography.rs) | 外部の BibTeX を利用し、複数の著者、和文と欧文、引用順、重複と欠落、引用先のリンク、書誌の変更を通して確かめる。本文以外も含めて実原稿の紙面を確認する |
| VM とコンパイル | [初回の内訳](../verification/2026-12-18-compile-phases/README.md)、[編集時の比較](../verification/2026-12-19-yumark-column/README.md) | 通常例40本、別行式100個、上の実原稿で初回と編集を分ける。コンパイルと実行を別に計測し、どの処理を減らしたかを示す。診断、効果の順序、出力、参照と原稿位置を照合する |
| Playground の PDF | [通常の Playground](../../web/playground/README.md)、[Wasm の組版](../../crates/yu-core/examples/math_pdf/preview.rs)、[PDF の出力](../../crates/yu-core/examples/math_pdf/main.rs) | ブラウザで編集し PDF を生成、表示、保存する。ページ数、文字、数式、リンクをネイティブ出力と照合する。編集直後や失敗後に古い版を誤って保存しない。通常のコード実行も維持する |
| LS と構文ハイライト | [構文木](../../crates/yu-syntax/src/lib.rs)、[言語サーバー](../../apps/yulang-lsp/README.md)、[共通の解析](../../crates/yu-core/src/effect/nominal/syntax/script/editor.rs)、[過去の回復監査](../audit/ls-recovery-audit.md) | 未完成の入力でも解析を継続し、日本語・補助平面文字・改行の位置を実際のエディタと照合する。コードと原稿の境界、名前のスコープ、複数ファイルの変更、エラー後の復帰を扱う |

## 検証の進め方

1. [既存の書誌検査](../../tools/census/yumark_bibliography.py)で、同じキーを複数回引用した例、未登録キー、二重登録、定理と同名のキーを固定する。
   文献の入力と書式の拡張で[初出順の規則](../../lean/Yulang/CitationOrder.lean)を保つ。
2. 初回のコンパイル、編集時の再コンパイル、引数準備と VM、組版、描画を区別する。
   [表示時間の目安](yumark.md#ライブプレビューの高速化を終える目安2026-12-19提案)と、
   計測のばらつきを記録する。実行系の変更は純粋な計算と観測可能な操作の境界を確認してから採用する。
3. PDF と画面表示で同じ段落、数式の字形、リンク先を使う。配布時の転送量と初回起動も確認する。
4. 編集支援の検査はプログラムを実行せずに行う。編集中の内容がディスクと異なる場合と、
   文書を閉じた場合を含め、古い結果が新しい原稿に残らないことを確かめる。

公開 API と言語仕様はユーザーの決定を記録してから実装する。各検証には対象の版、
コマンド、入力、結果、未確認の範囲を添える。

## 文献の受け手と核

2026-12-19 のユーザー決定で、従来の `bibliography [work …]` に加えて
`\bibliography("refs.bib")` を使う。[仕様 6.2](../../spec/06-roles.md) の
`impl Display (list int)` と同様、閉じたリスト型を単項 role の受け手として使う。

核の [ReceiverIndex.exact_candidates](../../lean/Yulang/ReceiverIndex.lean) では
`list t` は `Term.app list [Term.app t []]` である。ここで扱うのは要素がスカラーまたは
引数のない名前付き型のときだけで、置換する変数はない。外側の構築子に加えて要素の型の
同一性まで比較すれば、この範囲での照合になる。型変数が未解決なら選択を保留し、
空リストでも要素の値を調べない。実装本体の検査には同じ要素型を使う。
一般の `list 'a` との重複、入れ子、Rust 実装との対応の証明はこの検査の範囲外。

`cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- --test-threads=3`
で型の違うリスト、同じ形の別の名前付き型、関連する効果行、空リストの注釈、
実装の重複、型が合わない実装本体を検査する。

## 入力形式と読み込み

2026-12-19 のユーザー決定。標準の入力は BibTeX と TOML。TOML の表名をキーとし、
`[odd]` の下に `kind = "article"` や `authors = ["青山", "佐藤"]` を書く。
書誌ごとにキー、種類、著者リストと省略可能な項目を持つレコードを作る。
`references format path` はそのレコードに書式を適用し、`entry key text` のリストを返す。
独自形式の読み手も同じリストを作って `bibliography` に渡せる。
従来の `bibliography_with mark format books` は保つ。

`resource::read "refs.txt"` は原稿の読み取り専用の操作である。核では文字列から
文字列を受け取る通常の操作であり、内側からハンドラを探索する。
利用者のハンドラが処理しなかったときに限り組版側が応答する。
ネイティブは親原稿のディレクトリ、ブラウザは開いた原稿セットを使う。
応答は実行のたびに取得する。通常の `std::io::file` の探索先と、
遅延ボックスの中で許す操作の集合は変えない。ホストによるファイル取得の正しさは
Lean の対象外。検査は `cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters resource_reads`。

## VS Code 拡張の公開を判断する目安〔2026-12-19、提案〕

数学論文の親と章を開き、未保存の式の編集、診断からの復帰、紙面と原稿の相互移動、
文献の変更、PDF 保存を一続きに試す。4 環境での VSIX の動作に加え、
既存の版からの更新と旧版への切り戻しを検査し、公開する版と発行者を決める。

現状の VSIX は言語サーバー、組版エンジン、書体を同梱する。
[手動で入れた VSIX は既定で自動更新が無効になる](https://code.visualstudio.com/docs/configure/extensions/extension-marketplace#_install-from-a-vsix)。
GitHub Releases にも VSIX を残し、GitHub Actions から同じ成果物を
[対象環境ごとに Marketplace へ配布する](https://code.visualstudio.com/api/working-with-extensions/publishing-extension#_platformspecific-extensions)
案を優先する。最初はプレリリースとし、拡張の版番号は公開ごとに進める。更新は VS Code に任せる。
本体のみの自動取得は、同梱版との互換性、検証、障害時の復元を別途決めてから扱う。
公開範囲は下の決定を参照。

### Marketplace の名前と既存 VSIX からの移行〔2026-12-19、ユーザー決定〕

[MaxXing の YuLang](https://marketplace.visualstudio.com/items?itemName=MaxXing.yulang)
は[別の言語](https://github.com/MaxXSoft/YuLang)用の拡張。
[配布版 0.0.3](https://MaxXing.gallerycdn.vsassets.io/extensions/maxxing/yulang/0.0.3/1615524218039/Microsoft.VisualStudio.Code.Manifest)
と[こちらの 0.3.0](https://github.com/momota1029/yulang/blob/v0.2.0-preview.3/apps/vscode/package.json)には三か所の重複があった。
[VS Code のマニフェスト仕様](https://code.visualstudio.com/api/references/extension-manifest#fields)
では `name` と `displayName` はそれぞれ Marketplace 全体で一意にする。
発行者付き ID だけを検索すると別の発行者が使う名前を見落とす。

| 従来の重複 | [VSIX 0.3.1](../../apps/vscode/package.json) からの扱い |
| --- | --- |
| `name = yulang` | `yulang-yumark` に変更。表示名は `Yulang and Yumark` を維持し、公開直前に再確認する |
| 言語 ID `yulang` | `yulang-yumark` に変更。メニュー、意味に応じた色分け、[言語クライアント](../../apps/vscode/src/extension.mjs)の `documentSelector` も合わせる |
| 拡張子 `.yu` | 原稿の拡張子を維持し、両言語を使う場合はワークスペースの `files.associations` で選ぶ |

新しい拡張 ID は `momota1029.yulang-yumark`。既存の VSIX を入れた利用者向けに、
[移行と切り戻し](../../apps/vscode/README.md#moving-from-the-020-or-030-vsix)と
[検査手順](../verification/2026-12-19-yumark-editors.md#vs-code-031-の拡張-id-と言語-id)を残した。
公開済みの VSIX とタグは維持した。Zed の
[登録先](https://github.com/zed-industries/extensions/blob/main/.gitmodules)は
[momota1029/yulang-zed](https://github.com/momota1029/yulang-zed)。

### Marketplace のプレリリース〔2026-12-19、ユーザー決定〕

発行者は [momota1029](https://marketplace.visualstudio.com/publishers/momota1029)。
VS Code 拡張を `0.3.1` からプレリリースとして配布する。CLI のタグと GitHub Releases は独立に管理する。
[Trusted Publishing](https://code.visualstudio.com/api/working-with-extensions/publishing-extension)
の設定は発行者の管理画面で確認する。所有者は `momota1029`、リポジトリは `yuami`（旧名 `yulang`）、
ワークフローは `marketplace.yml`、Environment は空欄とする。

1. `main` から [release.yml](../../.github/workflows/release.yml) を手動実行する。
   Windows x64、Linux x64、macOS arm64・x64 のテストを通した VSIX をその実行の成果物に残す。
2. [marketplace.yml](../../.github/workflows/marketplace.yml) を `main` から手動実行する。
   `run_id` は手順 1 の URL 末尾の数値、`version` は `apps/vscode/package.json` の版。
   検査後にソースが変わった場合は手順 1 からやり直す。比較の対象外は `notes/` と
   Marketplace 用のワークフローおよび検査スクリプトだけ。
3. [検査スクリプト](../../scripts/marketplace.py) が四つの版・発行者・対象環境・プレリリース指定を
   まとめて照合してから、同梱の VSIX を `vsce publish --oidc` で順に送る。
   途中で止まった場合は同じ実行番号と版で再実行する。公開済みの対象はスキップする。
   公開後は Marketplace の配布一覧で四環境を確認する。

ローカルでの照合は `gh run download "$run_id" --pattern 'yulang-*' --dir "$out"` と
`python3 -B scripts/marketplace.py "$out" "$version"`。この二つのコマンドは公開を行わない。

#### preview.29 と同じコミットから 0.3.30 を配布する場合〔2027-01-02、ユーザー決定〕

手順 1 のビルド中に `main` に組版の修正が入ったため、今回だけ手順 2 で `preview_29` を有効にできる。
GitHub で `v0.2.0-preview.29` をプレリリースとして公開した後、`run_id` に
[手動ビルドの実行番号](https://github.com/momota1029/yuami/actions/runs/53270106296)、
`version` に `0.3.30` を指定する。タグを push した際の実行番号は使えない。

タグと検査済みの手動ビルドがともに [`0ac8b47d3f`](https://github.com/momota1029/yuami/commit/0ac8b47d3f8e8e16d8c822d7a5e3c7a381202f81)
を指し、そのコミットが公開操作時の `main` の履歴に含まれることを照合する。
`apps/vscode/package.json` と `apps/vscode/package-lock.json` に差分がある場合も停止する。
手順 3 の四環境の検査は通常どおり行う。
