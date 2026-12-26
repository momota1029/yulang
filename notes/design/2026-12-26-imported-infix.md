# ファイルから取り込む中置演算子

Status: Draft

[`use` の仕様](../../spec/02-declarations.md) §2.4 の選択表記は 2026-12-26 のユーザー決定。
結合力と遅延引数は[字句と演算子](../../spec/01-lexical.md) §1.5 に従う。

[条件の作例](../../examples/infix/main.yu)では `use mod checks::{within, matches, should_match}` で
三つの名前を選ぶ。[宣言](../../examples/infix/checks.yu)で `within` の結合力を
`matches` より強くしたので、`12 matches 10 within 2` は `12 matches (10 within 2)` と読める。
`10 within 2` が返すレコードには、判定関数と失敗時に使う文字列が入る。
`should_match` はテストの実行時に両辺を一度ずつ評価する。この三語は作例内の定義である。

## 処理の範囲

ファイル先頭の `infix` と `lazy infix` の宣言、およびファイル直下の `use` で直接の子ファイルから
選んだ宣言を扱う。`mod checks;` に続く `use checks::within` でも同じ子を探す。
最初の構文木からはモジュールと選択だけを読み、選択した綴りを加えた後に本文を検査する。
構文と値の解決には同じ版の子ファイルを使う。別名には元の結合力と遅延指定が付く。
再公開を経た結合力の伝播、ブロック内だけの取り込み、ほかの位置の演算子は今回の実行範囲に含めない。

## 核との対応

[SiblingModules](../../lean/Yulang/SiblingModules.lean) の `Value` 一つに演算子本体を置く。
`Import.named` と `Import.glob` で得た同じ宣言位置を `f` とする。
左右を結合力でまとめた後の `a op b` は、通常なら `(f a) b`、遅延なら
`(f (\() -> a)) (\() -> b)` に対応する。後者で引数の計算が走るのは本体がその関数を呼ぶときである。
必要な計算は既存の関数抽象と適用で表せる。構文木からの変換、結合力の選択、Rust の評価との対応は未証明。
