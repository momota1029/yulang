# 原点を通る線形回帰

## 切片を固定した校正　`std::stats::origin`

[校正直線の実行例](origin.yu)では入力が 0 のとき平均応答が 0 と分かっている場合を扱う。
`lm_origin rows y` と `weighted_lm_origin weights rows y` は入力行列をそのまま使い、
切片を自動で追加しない。`std::stats::methods` の `Fit` から同名のメソッドを使える。

```yulang
use std::stats::methods::*

my x = [[1],[2],[3],[4],[5],[6]]
my m = x.lm_origin [2.2,4.3,6.1,7.9,10.5,11.8]
say m.summary
say: m.predict [[0],[1.5]]
say: m.mean_interval 0.95 [[0],[1.5]]
say: m.prediction_interval 0.95 [[0],[1.5]]
```

`origin_model` は `Predictor`、`CoefficientModel`、`FittedValues`、`LikelihoodFit` に対応する。
列の単位をそろえて QR 分解し、係数と標準誤差を元の単位で返す。重みは正の相対精度とし、
各行の誤差の分散は σ² をその重みで割った値とする。列は独立で、行数は列数より多く必要である。

- `origin_vcov` は係数の共分散行列、`origin_loglik` は重みを固定した正規誤差の最大対数尤度を返す。
  情報量規準では係数に分散の 1 パラメータを加える。
- `origin_summary` の `uncentered_r_squared` は原点を基準にした決定係数。分母は
  応答の重み付き二乗和で、切片ありの `lm_summary` の決定係数とは基準が異なる。
  F 検定の帰無仮説は全係数が 0 である。分散が 0 なら検定と最大対数尤度は使えない。
- `origin_interval level model rows` は平均応答の点ごとの t 区間。
  `origin_prediction_interval` は重み 1 の独立な将来の観測に対する区間を返す。
  原点で平均応答の標準誤差は 0 だが、将来の観測には誤差が残る。
