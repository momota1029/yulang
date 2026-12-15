# Yulang3 利用者向け文書（下書き）

Y3 の公開サイト用のガイド。2026-12-15 に Claude が書き始めた。
サイトの設定（VitePress の config、`pages.yml`）はまだ置いていない。公開サイトは変更していない。

## ページ

| 日本語 | 英語 | 内容 |
|---|---|---|
| `ja/guide/index.md` | `guide/index.md` | はじめに：概要、試し方、最初のプログラム、束縛と公開 |
| `ja/guide/values.md` | `guide/values.md` | 値と関数：数・文字列、list・tuple・record、関数、case、struct、可変な束縛、早期 return |
| `ja/guide/effects.md` | `guide/effects.md` | エフェクト：`act` と `catch`、継続、型の中の行、非決定性、エラー |
| `ja/guide/roles.md` | `guide/roles.md` | role：宣言と実装、制約、derives、関連型 |

## 例の検査

ページ中の ` ```yulang ` ブロックはすべて Y3 の CLI で実行する。直後に ` ```text ` ブロックがあれば、標準出力と完全一致を求める。

```sh
cargo build --release -p yu-core --features syntax --bin yulang
python3 web/docs/tools/check_examples.py --bin target/release/yulang web/docs/guide/*.md web/docs/ja/guide/*.md
```

`--fill` を付けると、` ```text ` ブロックを実際の出力で書き直す。
型を示す ` ```text ` ブロック（`yulang check --types` の出力）は自動では検査しない。書いた時点で手で照合した。

2026-12-15、`5996acf1b` の作業ツリーで 58 例すべて通過。

## ガイドに書けなかったもの

Y2 の文書や spec にあるが、今の Y3 で動かなかったため、ガイドから外した書き方。
いずれも `5996acf1b` の作業ツリーでビルドした CLI で確かめた。
動くようになったらガイドに足す。

| 書き方 | 最小の例 | 結果 |
|---|---|---|
| 名前付き型変数を持つ effect 注釈 | `our run(action: [console] 'a): 'a = catch action: ...` | `Unsupported(TypeExpression)`。`[console] _` は動く |
| 自分で宣言した struct への `impl` | `struct sq { side: int }` の後に `impl Shape sq:` | `Unsupported(TypeExpression)`（`sq` の位置） |
| `with:` の中の引数なしの `impl` | `struct bag { count: int } with:` の中に `impl Size:` | `Unsupported(TypeExpression)` |
| 型引数付きの型への `impl` | `impl Container (box 'a):` | `Unsupported(TypeExpression)` |
| list 型の field | `struct bag { items: [int] }` / `items: list int` | `Syntax` / `Unsupported(TypeExpression)` |
| 複数の値を持つ enum の variant | `enum shape:` の `rect float float`、`rect(float, float)` | `Arity` / パターン側で `Unsupported(PatternCallTail)` |
| record を持つ enum の variant のパターン | `shape::circle { r } -> ...` | `NonExhaustiveCase` |
| list のパターン | `case xs: [] -> ...; [x] -> ...` / `[x, ..] -> ...` | `InconsistentTypes` / `Syntax`（spec §3b にある形） |
| record の項目の更新 | `my $p = { x: 1 }` の後に `&p.x = 5` | `Unsupported(IdentifierPattern)` |
| 文字列の大小比較 | `"a" < "b"` | `InconsistentTypes` |
| 型の分からない引数へのメソッド呼び出しを含む公開関数 | `pub show_all xs = xs.map (\x -> x.show)` | `InconsistentTypes`（`record {map}` を要求）。`[1, 2].map f` のように受け手の型が分かれば動く |

Y2 のガイド（5 ページ）とリファレンス（14 ページ）の例 240 本を Y3 でそのまま実行すると 107 本が通った（2026-12-15）。
失敗には、断片のため単独では動かない例や、意図的にエラーを示す例も含まれる。
