# 行・列の集計と重み

## 核での扱い

[配列と列](../../spec/04b-arrays.md)の添字、既存の整数、比較、関数適用、
安定な並べ替え、畳み込みを使う。言語の構文やホスト操作は追加しない。
[BiocSummaries](../../lean/Yulang/BiocSummaries.lean) は検査済みの有限な列を扱う。

- `one_pass`、`stored_moments` は重み `w` と測定値 `x` の組から
  `Σwx` と `Σwx²` を一度で集め、`wx = 0` の組を省略できることを表す。
  `W = Σw` と `Σw²` は値がゼロの位置も含めて別に求める。
  分子 `W Σwx² − (Σwx)²` の中心化、相対重み、反復回数の分母は
  [StatisticsWeights](../../lean/Yulang/StatisticsWeights.lean) の
  `centered`、`offDiagonal`、`grid`、`frequency` に従う。
- `missing_mass` は対象外の重みの合計を差で表す。
  `gap_after_prefix` は、正の重みを持つ位置とその部分列が同じ接頭部を持ち、
  その直後が異なるという条件のもとで、最初の違いを取り出す。逆順でも使える。
- 重みの中心位置を 2 倍し、通過済みの重みが `a` なら次を `2a + w` とする。
  `center_gap`、`run_bounds` は正の重みのときの中心位置の順序と区間の両端を扱う。
  `constant_segment` は同じ値の間を線形補間した分子、`shift_interpolation` は
  補間と拡大・平行移動の関係を扱う。同値の区間の外側から補間するときは
  **区間の最初と最後に来た重み**が必要。
- 整数の重みを繰り返しとみなす場合は各区間の端の重みを 1 とする。
  `repeated_interval` は繰り返しに含まれる中央位置の条件を示す。
  `half_mass` は中央がちょうど境界にあるときの分子が両端の値の和になることを示す。
- `virtual_order` は値の並びの途中に同じ値が並ぶ場合の添字を扱う。
  `any_hit` と `all_hit` は個数による判定、`picks` は各位置で指定した相手軸の添字を読む式を扱う。

`lake build --wfail Yulang.BiocSummaries` と `lake env lean --trust=0` で
[監査対象](../../lean/Audit.lean)の 14 件を確認した。依存公理の和集合は
`propext`、`Classical.choice`、`Quot.sound`。
個々の等式と前提を対象とし、整列・探索の実装、binary64 への変換と丸め、
外部パッケージとの一致、Yulang の実行全体はこれらの主張に含めない。
