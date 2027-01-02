# リファレンスの更新

[English](./README.md)

[日本語版](./ja/reference/index.md)と[英語版](./en/reference/index.md)はMarkdownで読める。
サイトの検索では、各章の本文と`lib/std`の宣言を一緒に探せる。
ビルド時に`yuami doc`で宣言の位置、文書コメント、処理系が表示できる型を取得する。

## ローカルで読む

リポジトリのルートで、Rust、Node.jsとnpmを使ってビルドする。
ガイドと同じVitePress、テーマ、Yuamiの構文強調を使う。

```sh
npm ci --prefix web/docs
npm --prefix web run build:docs
python3 -m http.server 4173 --bind 127.0.0.1 --directory web/dist
```

[日本語版](http://127.0.0.1:4173/ja/reference/)か[英語版](http://127.0.0.1:4173/reference/)を開く。
検索語は`?q=split_once`のようにURLに残る。
Playgroundを含むサイト全体の手順は[ガイドのREADME](../docs/README.md)にある。

## 章と例を追加する

1. `ja/reference/`と`en/reference/`に同名のMarkdownファイルを作り、先頭の`#`に章名、`##`に検索結果から開く見出しを書く。
   見出しに記号や関数名を載せる場合はインラインコードで囲む。
   [翻訳対の規範](../../notes/style/writing-rhythm-guide.md#翻訳対)に従い、節の順序、例と対応する出力、リンク先をそろえる。
2. [日本語の目次](./ja/reference/index.md)、[英語の目次](./en/reference/index.md)と[サイドバー](./.vitepress/config.mts)の`chapters`に追加する。
   章同士のリンクは`./functions.md`のように書く。
3. 実行例は単独で動く`yuami`のコードブロックにし、直後の`text`に標準出力を置く。
   リポジトリのルートから実行して出力を照合する。
   `CARGO_TARGET_DIR`を設定している場合は、`--bin`にその配下の実行ファイルを指定する。

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
python3 web/docs/tools/check_examples.py --bin target/debug/yuami web/reference/en/reference/*.md web/reference/ja/reference/*.md
```

`sh`のコマンド、型表示、複数ファイルを使う例は別に動作を確かめる。
`npm --prefix web run build:docs`は各章と節のリンク、索引の行番号、代表的な検索結果を[ビルド後の検査](./check.mjs)で確かめる。

[CLIの章](./ja/reference/cli.md)にある`yuami doc`の例は、一つの`yuami-fragment`ブロックに収める。
ビルドはこの原稿を`examples/main.yu`に保存し、同じ処理系で`examples/api.html`を生成する。
例を変更したら、[ビルド後の検査](./check.mjs)で確認する型と強調箇所も見直す。

## 標準ライブラリの宣言を説明する

[文書コメント](./ja/reference/syntax.md)を`lib/std`の公開宣言に付ける。
たとえば`--`から始めた説明を宣言と同じ深さで直前の行に置く。
空行、別の文、通常のコメントを挟むと直前の説明としては扱わない。
文書の中身は検索結果にテキストとして表示する。

英訳は[対訳表](./en/comments.json)に、抽出したコメントの全文をキーとして登録する。
原文を直したら、同じ変更でキーと英訳を更新する。
対訳がなければ原文を使い、原文に対応しない古いキーが残っているとビルドを止める。
両言語で宣言と行番号は共通である。

[抽出器](../../crates/yu-syntax/src/documentation.rs)は`yu-syntax`の構文木を使い、[対象の宣言](./ja/reference/library.md)を定義順に取り出す。
標準ライブラリのパス順に並べ、構文エラーや解釈できない公開宣言があればビルドを止める。
次のコマンドで抽出器を検査し、推論した型を含むJSONを標準出力に書き出せる。

```sh
cargo test --locked -p yu-syntax --example reference_index
cargo run --locked -q -p yu-core --features syntax --bin yuami -- doc --std --json
```

Pagesでは`GITHUB_SHA`を使ってビルド元の行にリンクする。
ローカルビルドのリンク先は既定で`main`になる。
[ビルド](./build.mjs)が生成する`lookup.json`と節の対応表`alternate.json`は編集しない。

## 作品集を更新する

[作品集](./ja/reference/gallery.md)に載せる章では、完成版のプログラムを一つの`yuami-fragment`ブロックに収める。
[ビルド](./build.mjs)は各言語の公開先にある`examples/`に、[projects.mjs](./projects.mjs)で指定したファイル名で原稿を出力する。
各章と作品集から同じ原稿をダウンロードできる。
途中の短い例はほかの章と同様に`yuami`ブロックに入れ、出力を添える。

プログラムを変更したときは、ダウンロードしたファイルを記事の手順で実行し、[previews](./previews/)の対応するファイルを更新する。
PDFとベルの動画、両者の縮小画像は言語ごとに用意し、ゲーム画面、和音の音声、無音動画は日英で共有する。
『Solar Snap』の画面にはキーを押さずに1.28秒進めた時点の描画を使った。`gems.png`は宝石を6回クリックした後の600×360の画面である。
音声の図は`chord.wav`の波形である。動画の表紙には`scene.mp4`の1.86秒の時点と、`echo-*.mp4`の0から数えて11番のフレームを使った。
ビルド後に両言語で再生とダウンロードを確かめる。
