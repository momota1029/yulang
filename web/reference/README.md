# 日本語リファレンスの更新

[目次と本文](./ja/reference/index.md)はMarkdownで読める。
サイトの検索では、各章の本文と`lib/std`の宣言を一緒に探せる。
ソースの位置と文書コメントはビルド時に取得する。

## ローカルで読む

リポジトリのルートで、Rust、Node.jsとnpmを使ってビルドする。
ガイドと同じVitePress、テーマ、Yulangの構文強調を使う。

```sh
npm ci --prefix web/docs
npm --prefix web run build:docs
python3 -m http.server 4173 --bind 127.0.0.1 --directory web/dist
```

[リファレンス](http://127.0.0.1:4173/ja/reference/)を開く。
検索語は`?q=split_once`のようにURLに残る。
Playgroundを含むサイト全体の手順は[ガイドのREADME](../docs/README.md)にある。

## 章と例を追加する

1. `ja/reference/`にMarkdownファイルを作り、先頭の`#`に章名、`##`に検索結果から開く見出しを書く。
   見出しに記号や関数名を載せる場合はインラインコードで囲む。
2. [目次](./ja/reference/index.md)と[サイドバー](./.vitepress/config.mts)の`chapters`に追加する。
   章同士のリンクは`./functions.md`のように書く。
3. 実行例は単独で動く`yulang`のコードブロックにし、直後の`text`に標準出力を置く。
   リポジトリのルートから実行して出力を照合する。
   `CARGO_TARGET_DIR`を設定している場合は、`--bin`にその配下の実行ファイルを指定する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
python3 web/docs/tools/check_examples.py --bin target/debug/yulang web/reference/ja/reference/*.md
```

`sh`のコマンド、型表示、複数ファイルを使う例は別に動作を確かめる。
`npm --prefix web run build:docs`は各章と節のリンク、索引の行番号、代表的な検索結果を[ビルド後の検査](./check.mjs)で確かめる。

## 標準ライブラリの宣言を説明する

[文書コメント](./ja/reference/syntax.md)を`lib/std`の公開宣言に付ける。
たとえば`--`から始めた説明を宣言と同じ深さで直前の行に置く。
空行、別の文、通常のコメントを挟むと直前の説明としては扱わない。
文書の中身は検索結果にテキストとして表示する。

[抽出器](../../crates/yu-syntax/examples/reference_index.rs)は`yu-syntax`の構文木を使い、[対象の宣言](./ja/reference/library.md)を定義順に取り出す。
標準ライブラリのパス順に並べ、構文エラーや解釈できない公開宣言があればビルドを止める。
次のコマンドで抽出器だけを検査し、JSONを標準出力に書き出せる。

```sh
cargo test --locked -p yu-syntax --example reference_index
cargo run --locked -q -p yu-syntax --example reference_index
```

Pagesでは`GITHUB_SHA`を使ってビルド元の行にリンクする。
ローカルビルドのリンク先は既定で`main`になる。
生成した`web/dist/ja/reference/lookup.json`は編集しない。
