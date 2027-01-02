# Yuami 0.2.0-preview 利用者向け文書

0.2.0-preview の公開サイト用のガイド。2026-12-15 に Claude が書き始めた。
サイトの設定は `.vitepress/` にある（Yulang2 の設定を元にした）。

## ガイドの原稿

[日本語版](./ja/guide/index.yu)と[英語版](./guide/index.yu)の各章は、Yuamiで実行できるYumark原稿である。
章の冒頭で`...`以降の本文を[リファレンスと共通の描画処理](../edition.yu)に渡す。
次のコマンドをリポジトリのルートで実行すると、最初の章をMarkdownで読める。

```sh
cargo run --locked -q -p yu-core --features syntax --bin yuami -- run web/docs/ja/guide/index.yu
```

章を追加するときは、日英の原稿に同じファイル名を付け、[目次](./.vitepress/config.ts)の両言語に登録する。
章へのリンクは`[値と関数](./values.yu)`のように原稿を指す。
ビルド時に章のプログラムを実行し、`.generated/`に出力したMarkdownをVitePressでHTMLに変換する。
コードブロックに書いた例は文字列として扱い、原稿と描画結果の一致を検査する。

手元でガイドを読みながら編集するには、RustとNode.jsを用意し、次のコマンドを実行する。

```sh
npm ci --prefix web/docs
npm --prefix web/docs run dev
```

表示されたURLの`/ja/guide/`か`/guide/`を開く。
章の原稿か`web/edition.yu`を保存すると、プレビューが更新される。

## サイトのビルド

playground（`web/playground`）を土台に、このガイドを同じ `web/dist` に重ねる。
ルート `/` が playground、`/guide/` と `/ja/guide/` がガイドになる。

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --bin wasm-bindgen --version '=0.2.130' --locked
npm ci --prefix web/playground
npm ci --prefix web/docs
npm --prefix web run build        # Playground、ガイド、リファレンスをビルドする
npm --prefix web run build:site   # ビルド済みのPlaygroundにガイドとリファレンスを重ねる
npm --prefix web run build:docs   # ガイドとリファレンスをビルドして検査する
```

公開は `.github/workflows/pages.yml`。main に `web/`・`apps/`・`crates/` などの変更が入ると公開し、手動でも実行できる。2026-12-16 に Yulang2 のサイトから差し替えた。
サイトは main から作られるので、main に入るまでは公開されない。

## ページ

| 日本語 | 英語 | 内容 |
|---|---|---|
| [`ja/guide/index.yu`](./ja/guide/index.yu) | [`guide/index.yu`](./guide/index.yu) | はじめに：概要、試し方、最初のプログラム、束縛と公開 |
| [`ja/guide/values.yu`](./ja/guide/values.yu) | [`guide/values.yu`](./guide/values.yu) | 値と関数：数・文字列、list・tuple・record、関数、case、struct、可変な束縛、早期 return |
| [`ja/guide/effects.yu`](./ja/guide/effects.yu) | [`guide/effects.yu`](./guide/effects.yu) | エフェクト：`act` と `catch`、継続、型の中の行、非決定性、エラー |
| [`ja/guide/roles.yu`](./ja/guide/roles.yu) | [`guide/roles.yu`](./guide/roles.yu) | role：宣言と実装、制約、derives、関連型 |

## 例の検査

ページ中の ` ```yuami ` ブロックはすべて 0.2.0-preview の CLI で実行する。直後に ` ```text ` ブロックがあれば、標準出力と完全一致を求める。

```sh
cargo build --release -p yu-core --features syntax --bin yuami
python3 web/docs/tools/check_examples.py --bin target/release/yuami web/docs/guide/*.yu web/docs/ja/guide/*.yu
```

`--fill` を付けると、` ```text ` ブロックを実際の出力で書き直す。
型を示す ` ```text ` ブロック（`yuami check --types` の出力）は自動では検査しない。書いた時点で手で照合した。

2026-12-15、`287316f2a` でビルドした CLI で 68 例すべて通過（`5996acf1b` 時点の 58 例に、文字列の比較・list のパターン・enum・項目の更新・struct への `impl` を足した）。`5738a6ece` で record の表示と struct の項目の更新に差し替え、引き続き 68 例すべて通過。

2026-12-16、`bd79c7c29` でビルドした CLI で 78 例すべて通過。list 型の field、名前付き型変数の effect 注釈、`with:` の中の引数なしの `impl`、型引数付きの型への `impl`、引数に型を書いてメソッドを呼ぶ例を足した。

2026-12-17、`3b9e5f726` でビルドした CLI で 78 例すべて通過。

## ガイドに書けなかったもの

Yulang2 の文書や spec にあるが、当時の 0.2.0-preview で動かなかったため、ガイドから外した書き方。
いずれも `5996acf1b` の作業ツリーでビルドした CLI で確かめた。
動くようになったらガイドに足す。

| 書き方 | 最小の例 | 結果 |
|---|---|---|
| 名前付き型変数を持つ effect 注釈 | `our run(action: [console] 'a): 'a = catch action: ...` | 動く（`d60f4cfe8`） |
| 自分で宣言した struct への `impl` | `struct sq { side: int }` の後に `impl Shape sq:` | 動く（`6d6ae1cbf`） |
| `with:` の中の引数なしの `impl` | `struct bag { count: int } with:` の中に `impl Size:` | 動く（`6d6ae1cbf`） |
| 型引数付きの型への `impl` | `impl Container (box 'a):` | 動く（`6d6ae1cbf`） |
| list 型の field | `struct bag { items: [int] }` / `items: list int` | `list int` は動く（`1ecce6417`）。`[int]` は仕様差（§4.1） |
| 複数の値を持つ enum の variant | `enum shape:` の `rect float float`、`rect(float, float)` | 動く（`011a395fc`） |
| record を持つ enum の variant のパターン | `shape::circle { r } -> ...` | 動く（`011a395fc`） |
| list のパターン | `case xs: [] -> ...; [x] -> ...` / `[x, ..] -> ...` | 動く（`84de598e1`）。`[]` と `[x]` だけでは長さ 2 以上が未網羅 |
| record の項目の更新 | `my $p = { x: 1 }` の後に `&p.x = 5` | 動く（`525594d34`）。§3.1 に従い初期値は `{x:1,}` と書く |
| 文字列の大小比較 | `"a" < "b"` | 動く（`dde5eb168`） |
| 型の分からない引数へのメソッド呼び出しを含む公開関数 | `pub show_all xs = xs.map (\x -> x.show)` | 仕様差（§6.4）。未注釈では `map` field を要求する。`show_all (xs: list 'a)` は動く（`8ed5f6604`） |
| record をそのまま表示する | `my p = { x: 1, y: 2 }` の後に `say p` | 動く（`ab54f434e`） |
| struct の項目を更新する | `struct pt {x:int, y:int}` と `my $p = pt {x:1, y:2}` の後に `&p.x = 5` | 動く（`ab54f434e`） |

Yulang2 のガイド（5 ページ）とリファレンス（14 ページ）の例 240 本を 0.2.0-preview でそのまま実行すると 107 本が通った（2026-12-15）。
失敗には、断片のため単独では動かない例や、意図的にエラーを示す例も含まれる。
