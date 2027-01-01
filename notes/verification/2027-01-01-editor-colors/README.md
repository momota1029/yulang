# 入力直後の色と解析後の色

2027-01-01。Playground の入力直後に表示する色を、同じソースを Wasm で解析して得た色と比較した。

![同じコードをライトとダークで表示した例](sigils.png)

上の図は Chromium で解析後のエディタの配色を左右に並べたもの。
`$total` と `&total` は表示するときだけ分け、参照の記号を同じ色で示す。
[解析側の識別子](../../../crates/yu-core/src/effect/nominal/syntax/script/editor.rs)は一つの範囲を持ち、
名前の解決、型検査、実行、Lean の核に変更はない。

## 結果

表の変更前・変更後は、解析結果が届くと前景色が変わる位置の数。空白類を除く UTF-16 単位で数えた。
旧版の仮表示と新版の仮表示の両方を、新しい sigil の配色を含む同じ解析結果と照合した。
[共通スタイル](../../../web/playground/preview/editor.css)で両テーマとも同色の組
（関数とメソッド、キーワードと演算子など）は一致とする。波線、挿入位置、選択範囲は数えない。

| 入力 | ファイル数 | 比較した位置 | 変更前 | 変更後 |
| --- | ---: | ---: | ---: | ---: |
| Playground の収録例を初めて開く | 29 | 8,562 | 2,369 | 64 |
| 上記のうち、最初の数値の末尾に `1` を入力 | 25 | 7,798 | 2,194 | 8 |
| `examples/01_*` から `20_*` のうち収録例と重複しないものを初めて開く | 19 | 6,558 | 1,456 | 158 |

収録例は仮表示の調整にも使用した。数値の編集では、編集前の全文の解析結果を一度だけ渡し、
編集後の全文を改めて解析して比較した。複数行の移動や構文が途切れている間の一致率は測っていない。
色の一致から名前解決の正しさや入力遅延は分からない。

[仮表示](../../../web/playground/preview/colors.js)は文字列、コメント、原稿を区別し、
宣言や呼び出しの形を手掛かりにする。直前の解析から引き継ぐのは表示に使う範囲と種類のみ。
型に依存するメソッド、別ファイルで宣言された演算子、複雑なパターンの束縛などは解析後に色が変わりうる。
Yumark の本文、数式とコード例は別にブラウザーと単体テストで扱い、表には含めない。

## 再現方法

[比較スクリプト](compare.mjs)はリポジトリのルートで起動する。Node 26.14.0 と
wasm-bindgen 0.2.130 を使用した。旧版の表示処理は `8a846fbca5` から取り出す。
対象はこの記録と同じ版のソースと実行例。個々の違いを調べるときは `DETAIL=1` を指定する。

```sh
set -eu
old=$(mktemp --suffix=.ts)
trap 'rm -f "$old"' EXIT
git show 8a846fbca5:web/playground/src/highlight.ts > "$old"
CARGO_PROFILE_RELEASE_OPT_LEVEL=2 sh web/playground/scripts/build-wasm.sh
node notes/verification/2027-01-01-editor-colors/compare.mjs "$old"
node web/playground/scripts/colors.mjs
```

## 関連する検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` は成功。
- `cargo test --locked -p yu-core --features syntax --test editor_colors --test editor --test editor_members -p yulang-lsp --bin yuami-lsp -- --test-threads=2` の 47 件は成功。
- `web/playground` で `node scripts/colors.mjs`、`node_modules/.bin/tsc --noEmit`、
  `node_modules/.bin/vite build`、`node scripts/browser.mjs` は成功。Chromium 159.0.8154.58 を使用した。
  文書コメント内の参照の修正については開発用 Wasm を再ビルドし、上の比較表と全行一致すること、
  `-- \say($total)` と通常の参照を並べたときにコメント内に参照の色が現れないことを確認した。
- `node scripts/check-modes.mjs` は原稿の数式とコード例の色、補完、和文の PDF 出力まで成功。
  続く英語見本の検査で期待 2 ページに対し 3 ページとなり停止した。
  [以前の検査](../2027-01-01-receiver-lambda.md)にも同じ不一致がある。期待値を維持し、それ以降の項目は未確認。
  単一 HTML 版は別途ブラウザーで起動、紙面の表示と色分けを確認した。
