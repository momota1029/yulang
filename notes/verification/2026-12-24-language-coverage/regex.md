# 正規表現の検索、分割、リテラル置換

2026-12-24。対象は `13774f39f7` の [標準モジュール](../../../lib/std/text/regex.yu) と
[§8.5](../../../spec/08-errors-std.md) の対応。検索の実装はロックファイルにある
Rust regex 1.13.2。引数を受け取った時点でパターンをコンパイルする。
同じ式を何度も使う場合のコンパイル費用はこの検査で測っていない。

[実行例](../../../crates/yu-core/tests/cps_runtime/regular.rs)は参照 VM を Preview
で動かし、通常のレジスター実行、単独コンパイル、計数付き実行で出力を照合する。
選択肢の優先順、最短・最長、空の一致、不一致、連続する区切り、末尾の空文字列、
書記素の途中、Unicode のプロパティ、置換文字列の `$1` とバックスラッシュを検査した。
不正な式は理由のある失敗として返る。利用側で引数の型が違えばコンパイル時に拒否する。
初回と再利用時の型、内部操作が標準モジュールの外から直接呼べないことも検査した。

[内部の捕捉列](../../../crates/yu-core/src/recursive/branch/vm/primitive/regular.rs)
では一致した空文字列と参加しなかった組を区別する。この版の公開関数は
`is_match`、`find`、`find_all`、`split`、`replace_all` の五つ。
パーサ DSL の照合とは独立している。

- 既定のスタックで `syntax` の `cli_cps`、`cps_runtime`、`script_text`、
  捕捉列と標準インターフェースの単体テストの合計 498 件が成功した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `yu-core` の既定機能を外した検査、Wasm 向け Playground の検査、
  LS、Playground と構文ラベルのテストが成功した。
- `syntax,pdf,jit,cps-experiment` で 4,299 件が成功し、36 件が既定の除外になった。
  フォントを指定した再検査は 22 件が成功した。
- `lake build --wfail` は 2,713 ジョブ、`lake env lean --trust=0 Audit.lean` と
  24 実行例が成功した。[StandardText](../../../lean/Yulang/StandardText.lean)
  の追加三補題が使う公理は `propext` と `Quot.sound` の範囲だった。
  選択済みの一致を仮定する。エンジンの探索や生成コードとの一致は証明範囲に含めない。

## 捕捉列の追加（2026-12-26）

最初の一致を 0 番の `just` に入れる。例として `(a)?()(β)` を `zββ` に
適用すると `ok [just "β", nil, just "", just "β"]` を得る。不一致は
`ok []`、構文エラーは空でない理由付きの `err` になる。標準インターフェースを
単独で検査する段階では、`map` の既定実装がある別モジュールを開かない。
そこで捕捉の位置を昇順に畳み込み、公開関数の中で `opt` の列を作る。

`cargo test --locked -p yu-core --features syntax --test cps_runtime -- regular::`
の 8 件が成功した。§7.6 の構成子引数の表示では結合文字が引用されるため、
表示のほか、捕捉した部分と元の文字の値が等しいことも比較した。単独の呼び出しに
依存しない公開型、通常の引数検査、内部操作の非公開性も確認した。
