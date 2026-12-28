# 曲線の座標を正確な十進表記に変換する

[計画](plan.md)に沿って VM を調べ、標準ライブラリの曲線の式、座標の精度、図形の命令列を保った。
[数値の仕様](../../../spec/03-expressions.md)の演算や変換に変更はない。
参照は [Fresh.Number.showFloat](../../../lean/Fresh/Number.lean) の全桁の十進表記。
負のゼロ、非有限値、整数のときの小数点以下 1 桁も維持する。

## 19 桁ごとの分割

既約な小数部分を `r / 2^(k+m)` とする。全桁の整数は `r × 5^(k+m)`。
先頭 m 桁は `r × 5^m` を `2^k` で割った商で、残りの k 桁は余りに `5^k` を掛けた値になる。
各部を左からゼロで埋め、末尾の有効な桁まで書けば丸めが生じない。
小数が 63 桁以内、整数部が 64 ビット以内のとき、m = 19 として高々 3 回分割する。
それを超える場合は従来と同じ桁数指定で出力する。VM 内の表示では通常の指数の値を
68 B の `ArrayString` に書き、そこから直接 `Arc<str>` を作る。動作に必要な機能は
`syntax` に含まれる。バッファに入らない場合は長さ制限のない経路を使う。

[Decimal.lean](Decimal.lean) で `split` は分割式、`bounds` は各桁と余りの範囲、
`product_fits` と `last_fits` はそれぞれ 128 ビットと 64 ビットでの積の上限を
自然数について示す。`lean/` で次を実行した。使用公理は順に `propext`、
`propext` と `Quot.sound`、なし、`propext`。
Rust のビット演算や文字列出力と参照処理系の対応は検査例で照合した。

```sh
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-curve-execution/Decimal.lean
```
