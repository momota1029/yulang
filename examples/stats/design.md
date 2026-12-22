# 対比、交互作用と推定結果

## 因子を列に展開する　`std::stats::design`

[群ごとに傾きを変える例](design.yu)では、各行を「数値、群の指示変数、両者の積」の順に並べる。
`lm` は切片を加えるので、2 群の切片の差は係数 2、傾きの差は係数 3 に入る。
群番号と列番号は 0 から数える。

```yulang
use std::stats::design::*
use std::stats::methods::*

my x = [[0],[1],[2],[3],[0],[1],[2],[3]]
my code = treatment_contrasts 0 2
my g = [0,0,0,0,1,1,1,1].contrast_rows code
my fit = (x.cross_features g).lm [1,2,4,4,2,4,5,9]
say fit.coefficients
say: fit.predict ([[4],[4]].cross_features ([0,1].contrast_rows code))
```

- `treatment_contrasts base k` は `k` 水準のうち `base` の全列を 0 にする。
  `sum_contrasts k` は最後の水準をすべて −1 にして各列の和を 0 にする。
  `helmert_contrasts k` の第 `j` 列（1 始まり）は最初の `j` 水準を −1、次を `j`、残りを 0 にする。
- `contrast_rows matrix codes` は水準番号に対応する行を選ぶ。文字データなら
  `encode_factor levels matrix labels` に学習時の水準の順序を固定して渡す。
  予測時に一部の水準が出現しなくても列数は同じ。未知の水準は拒否する。
- `bind_features left right` は行を対応させて左右の列を連結する。
  `interaction_block left right` は左右から 1 列ずつ選んだ積を左の列が先に変わる順に並べる。
  `cross_features` は左右の主効果、積の順に返す。各ブロック内での積は作らない。
  これらの変換は `DesignMatrices` のメソッドでも使える。

## 推定量の共通操作　`std::stats::estimates`

`CoefficientModel` に係数の個数、各推定値と標準誤差を渡すと、`estimates` が列をまとめる。
`wald_table level` は標準正規分布、`student_table level df` は指定した自由度の
t 分布で両側検定と点ごとの区間を計算する。標準誤差 0 の係数は検定できない。
`cox_model` では収束を検査する。反復推定の結果を自分で変換する場合は先に収束を確認する。

```yulang
use std::stats::methods::*

my y = [1,3,4,3,6]
my fit = [[1],[2],[3],[4],[5]].lm y
say: fit.as_estimates.student_table 0.95 (1.0*fit.df)
say: (fit.as_fitted y).fitted_pairs
```

`as_estimates` は `coefficients` と `stderr` のあるレコードを `regression_estimates` に、
`as_fitted fit y` は応答と `fit.fitted` を `regression_values` にまとめる。
`FittedValues` は件数、各観測値と予測値を提供し、`fitted_pairs` が観測値、予測値、
差（観測値 − 予測値）を返す。`ModelReports` が同名のメソッドを提供する。

```yulang
use std::stats::estimates::*

struct slope {b:float, se:float} with:
    impl CoefficientModel:
        pub m.coefficient_count = 1
        pub m.coefficient_value i = m.b
        pub m.coefficient_error i = m.se

say: wald_table 0.95 (slope {b:1.2, se:0.3})
```
