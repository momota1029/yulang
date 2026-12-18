# 呼び出しの表記と型推論・実行の一致

2026-12-19。[正書法](../style/yulang.md)に沿って標準ライブラリを書き換えた際に見つかった三つの不一致を検査した。
[式の仕様 §3.3](../../spec/03-expressions.md) のうち、省略可能な先頭レコードの補完が起きず、同じ適用列になる場合を比較した。

## 再現と修正範囲

- `typeset` 内の `metric(f, size, ...)` を `metric f size: ...` に変えると、原稿のないファイルで `output_with_defaults` の推論が失敗した。
  C 風では、先頭の型が `metrics` と分かっていても補完の要否を保留し、戻り値の型を渡さずに比較を解こうとしていた。
  このため `wide` とそれに依存する関数の型が得られず、後段の問題が隠れていた。
  先頭がレコード以外と確定した呼び出しは、その場で引数と結果をつなぐ。
  また、本文がなくても `typeset` の描画関数の検査には `Render` の宣言が必要になる。
  この宣言は原稿の読み取りから切り離した。下の例は `--html` で `ready` を出力し、最後の行を
  `say manuscript::get()` に変えると `manuscript` が未定義になる。

  ```yulang
  use std::yumark::format::*
  use std::yumark::typeset::*
  say "ready"
  ```

- `builtin::str_partition("left right", " ")` はコード生成時に `Unsupported(CallTail)` になった。
  位置引数を一つずつ消費し、同じ括弧内の残りを次の入力に渡す。三引数のスライスで、途中で括弧を分けた場合と、
  各引数が左から一度ずつ出力を伴う場合も検査した。
- `var_ref` の検査が、保存とコールバックの呼び出しを ML 風に限定していた。
  `set:f get()` など七通りで参照の更新と読み出しを確認した。別の関数を呼ぶ場合、引数が多い場合、
  読み出しに整数を渡す場合は拒否される。

## 核との対応

[統合設計](../design/2026-12-15-unified-inference.md)の同じ適用から同じ制約を得る方針に沿う。
核では通常の適用を順に重ねる。厳格な引数の評価順については
[StrictApplication](../../lean/Yulang/StrictApplication.lean) が名前と型の解決済みの断片を扱う。
今回の Rust の表記の読み分け、補完判定、辞書選択、VM 命令への変換との対応はテストで検査した。
Lean の変更や証明の検査、速度の比較は行っていない。

## 検査手順

```sh
cargo test --locked -p yu-core --features syntax --no-fail-fast \
  --test local --test script_apply --test script_order --test script_text \
  --test script_rows --test script_incremental --test script_shape_diagnostics \
  --test script_reference_annotations --test script_partial_annotations \
  --test script_handlers --test script_methods --test yumark_chapters -- --test-threads=3
cargo test --locked -p yu-core --features syntax --lib 'script::rows::' -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

結合テスト 1,006 件、推論の内部テスト 79 件が成功した。計測用の計 12 件は既定どおり除外した。
差分検査では同じセッションで四通りに書き換え、毎回、一括検査と公開型・実行結果・出力を照合した。
整形、依存グラフ、ワークスペースの検査も成功した。
