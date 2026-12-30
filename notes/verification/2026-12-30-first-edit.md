# 最初の一か所を書き換えるときの Yuami

2026-12-30。CLI と Playground で例を実行し、一か所変え、エラーから戻るまでを調べた。
以下は実際の入力と出力に基づく評価である。初めて使う人の所要時間や、誤りの頻度は測っていない。

## 面白さと書きやすさ

[サイコロの和](../../examples/playground/dice.yu)では、2 個のサイコロの目を
`each` で一つずつ選び、`guard:` で和を指定し、`.list` で条件に合う組を集める。
この順で書くと、手で一組を確かめるときと同じ計算で全通りを調べられる。
たとえば和が 7 なら `(1, 6)` と `(6, 1)` は別々に出る。12 なら `(6, 6)` だけになる。
さらに最初の目を `a` として、二つ目の範囲を `a..6` に変えれば、順序を区別しない問題にできる。
少ない変更で問いそのものを変えられる点がこの例の魅力だ。

一方で、短く書ける呼び出しでは、どこまでが引数かを読み違えやすい。
特に次の違いは見た目が小さい。[式の仕様 §3.3](../../spec/03-expressions.md) と
[正書法](../style/yulang.md)に照らして実行した。

| 入力 | 結果 | 読むときの手掛かり |
| --- | --- | --- |
| `say: 1 + 2` と `say 1 + 2` | `3` と `InconsistentTypes` | 後者は `(say 1) + 2` |
| `double n + 3` と `double: n + 3` | `n = 2` なら 7 と 10 | 後者は和を 2 倍する |
| `add(2, 3)` と `add (2, 3)` | `my add x y = x + y` なら前者は 5、後者を `say:` に渡すと型エラー | 後者は組を一つ渡す |

## 直す順番と結果

1. **編集を失わない。** 変更前は同じ例を押すだけでも、別の例を見て戻っても原文に戻った。
   例ごとに空文字列を含む下書きをページ内で保持し、破棄を確認付きの操作に分けた。
   戻っただけでは停止済みのコードを再実行しない。再読み込み後の復元や、例をまたぐ REPL の履歴は対象外。
2. **失敗した位置から書き続ける。** `say (1 + 2` は従来 `10..10: Syntax` としか出なかった。
   パーサが既に持つ期待項目を CLI、REPL と Playground に渡し、行と挿入位置に加えて
   `expected` の後に必要な閉じ括弧を表示する。ブラウザでは結果欄の行から該当位置に移れる。
   パーサが項目を特定できない `my x =` などには、推測した記号を出さない。
3. **変更箇所を一つ示す。** [ツアー](../../examples/showcase.yu)には上限の 15 が三つある。
   斜辺の 15 だけを選択し、10 に変えて再実行すると、4 組のうち `(3, 4, 5)` と `(6, 8, 10)` が残る。
   サイコロと[コロン](../../examples/playground/colon.yu)にも日英の問いと選択ボタンを付けた。
   答えは通常の実行で得る。

次に調べたいのは、初見の人が例を閉じても応用できるかどうかだ。
「和が 8 で、同じ目の組を順不同で一度だけ出す」「足してから 2 倍する式を書く」
という二問を白紙から試し、止まった行と、診断だけで直せたかを記録するとよい。
現状の `InconsistentTypes` だけでは、空白やコロンが関係することは分からない。
関数適用と演算子のどこで型が食い違ったかを特定できた場合に、実際のまとまりを示すのが次の候補になる。

## 検証

比較の基準は `a5b95e39a8`。最初の CLI 試行には `ced55d4e80` も使った。
公開前に `f396781866` までの変更を取り込み、実装と例を含む `b9d2b13208` で再検証した。
Rust の対象テストは合計 157 件成功。WebAssembly は release プロファイルで
`CARGO_PROFILE_RELEASE_OPT_LEVEL=1`、`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=64` を指定した。

```sh
cargo test --locked -p yu-core --features syntax --test cli_input --test cli_repl --test editor --test script_shape_diagnostics -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test scripts play -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_lists original_showcase
cargo test --locked -p yu-core --features syntax --test script_aliases nested_sequence_fields_are_transparent_through_record_aliases
cargo test --locked -p yu-playground --lib -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
```

`web/playground` で `npm ci`、`npm run build:wasm`、`npm run build:yumark`、
`node_modules/.bin/tsc --noEmit`、`node_modules/.bin/vite build`、
`node scripts/browser.mjs` が成功。Chromium で 29 例と、編集、診断、停止、補完、REPL を検査した。
別途、日本語表示と 320 px 幅でも選択を確認した。

総合検査 `npm test` は失敗。次の二つは期待値を変更せず、比較用の画面でも確認した。

- `node scripts/check.mjs` は 1796 行目で停止。入れ子の `list` を持つレコードの別名を
  両版の Wasm が受理した。拒否を期待する検査は、`b9093f1e0f` で更新された
  [Rust 側の別名の検査](../../crates/yu-core/tests/script_aliases.rs)と食い違う。
- 別に実行した `node scripts/check-modes.mjs` は 159 行目で停止。
  同じ Yumark プレビューと書体を使うと、変更前後の画面で英語見本が期待 2 ページに対し 3 ページとなった。
  組版器の版ごとの比較と、これ以降の検査は行っていない。

変更は既存の構文診断の表示と編集操作、既存の式を使う例に限る。文法、型推論、実行規則、
[核の対象](../design/2026-12-15-unified-inference.md)は変えていない。Lean と Rust の全テストは実行していない。
