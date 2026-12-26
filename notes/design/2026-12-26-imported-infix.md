# ファイルから取り込む中置演算子

Status: Draft

[`use` の仕様](../../spec/02-declarations.md) §2.4 の選択表記は 2026-12-26 のユーザー決定。
結合力と遅延引数は[字句と演算子](../../spec/01-lexical.md) §1.5 に従う。

[条件の作例](../../examples/infix/main.yu)では `use mod checks::{within, matches, should_match}` で
三つの名前を選ぶ。[宣言](../../examples/infix/checks.yu)で `within` の結合力を
`matches` より強くしたので、`12 matches 10 within 2` は `12 matches (10 within 2)` と読める。
`10 within 2` が返すレコードには、判定関数と失敗時に使う文字列が入る。
`should_match` はテストの実行時に両辺を一度ずつ評価する。この三語は作例内の定義である。

## エラーの期待値

[鍵の作例](../../examples/infix/errors.yu)は `yulang test examples/infix/errors.yu` で試せる。
2026-12-26 のユーザー決定に従い、捕まえるエラー型を期待値の定義に置く。

```yulang
use mod checks::raises

my missing key =
    my accepts issue = case issue:
        key_err::missing actual -> key == actual
        _ -> false
    {wrap: key_err::wrap, accepts, label: "missing %{key.debug}"}

mod test keys:
    my unknown = lookup "lost" raises missing "lost"
```

`missing "lost"` は名前を付けて再利用できる。`raises` は作例の遅延中置演算子で、
通常実行では両辺を評価しない。テストでは先に右辺を一度評価し、得た `wrap` の中で左辺を一度実行する。
正常終了なら失敗、エラーなら `accepts` で種類と引数を調べる。`label` は失敗時の表示に使う。

## 戻り値の期待値

同じ作例の `with_default` は `catch` で `missing` だけを 0 に置き換える。
`denied` は呼び出し側に残る。正常な戻り値を期待する場合にも、このエラーをどう扱うかを指定する。
鍵の作例では、ファイル先頭で局所的な演算子 `returns` に `key_err::wrap` を渡す。

```yulang
my lazy infix (returns) 1.0.0 1.0.1 = checks::returning key_err::wrap
```

これで、値が見つかる場合と既定値を返す場合、拒否される場合を並べて書ける。

```yulang
mod test keys:
    my found = with_default "home" returns 42
    my fallback = with_default "lost" returns 0
    my still_denied = with_default "root" raises denied "root"
```

`returns` も通常実行では両辺を評価しない。テストでは先に右辺の期待値を求め、
左辺だけを `wrap` の中で実行する。どちらも一度ずつ評価する。正常終了なら `==` で値を比較する。
`with_default "root" returns 0` は `expected 0, got denied "root"` と報告する。
`key_err` と無関係なエラーは外側に届く。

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

`raises` と `returns` の左辺を受ける `() -> [_] _` は[章5.4–5.5](../../spec/05-effects.md)の
コールバックの指定である。処理する操作は `E::wrap` で決まる。
`raises` では右辺の期待値が、`returns` では演算子の定義がこの関数を選ぶ。
[ErrorEffects](../../lean/Yulang/ErrorEffects.lean) の `wrap` は該当する要求をエラー値に変え、
それ以外の要求を外に送る。`from` で結んだ型を含む場合は `wrapFrom` に対応する。
この作例のために核の操作は追加しない。

### 修飾名と部分適用

[章4.7](../../spec/04-types.md) の判定では、`checks::returning` は一つの関数名である。
三引数のうち `key_err::wrap` を渡す段では引数を束縛するだけで、残りの二引数を待つ。
したがって `returns` は使用ごとに型を具体化できる。同じファイルに
整数を期待するテストと文字列を期待するテストを並べられる。
この判定は通常の束縛にも適用する。例えば `ops::keep 1` と、同じ宣言を取り込んだ
`keep 1` は同じ段を消費する。引数が `0+1` のときはどちらも計算結果を共有する。

[UnifiedInference](../../lean/Yulang/UnifiedInference.lean) の `Stages.head` には
解決した宣言の情報を渡す。`::` で名前をたどるときに `Stages.apply` は増えない。
実引数を渡すときだけ `Stages.apply` とし、関数と引数をそれぞれ `remaining` で判定する。
Rust の名前解決からこの情報を得る部分の対応は未証明である。
