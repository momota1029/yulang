# 説明変数を使って生存曲線を推定する

[実行例](cox.yu) ・ [生存時間解析](survival.md) ・ [統計ガイド](README.md)

## Cox 比例ハザードモデル　`std::stats::cox`

```yulang
use std::stats::methods::*

my rows = [[1,0],[2,1],[3,1],[5,0],[6,0],[4,1],[2,1],[1,1],[3,1],[2,0],[1,0],[3,0]]
my times = [1,2,2,3,4,5,5,6,8,9,10,12]
my events = [true,true,true,false,true,true,false,true,false,true,true,false]
my fit = rows.coxph 30 times events
say fit.summary
say: fit.table 0.95
say: fit.hazard_ratio 0.95 [1,-1]
my curve = fit.curve [3,1]
say: curve.survival_values [0,1,4,5,7,10]
```

1 行が 1 観測。`times` は非負の時間、`events` はイベントのとき true、右打ち切りのとき false。
行列には一定の切片列を含めない。説明変数は追跡中に変化しないものを使う。
`coxph limit rows times events` は Efron 法で同時刻のイベントを扱う。
明示するには `coxph_efron limit rows times events` または `coxph_breslow limit rows times events`
を使う。メソッドでは `rows.coxph_breslow 30 times events` と書ける。既存の `coxph_ties` も利用できる。
同時刻かどうかは数値の一致で判定する。

戻り値 `cox_model` の `.summary` で `converged` と `iterations` を確認する。
反復上限 limit で停止した場合は `converged` が false になり、最終反復の値が残る。
係数表・ハザード比の対比・尤度比検定には収束が必要。定数列、イベントが 0 件の標本、
情報行列が特異な場合などには計算を停止する。

| メソッド | 関数 | 内容 |
| --- | --- | --- |
| `fit.table level` | `cox_table level fit` | 係数、標準誤差、1 単位のハザード比とその区間、Wald 統計量、両側 p 値 |
| `fit.hazard_ratio level c` | `cox_contrast level fit c` | 説明変数の差 c に対する対数ハザード比、標準誤差、ハザード比とその区間、検定 |
| `fit.likelihood_ratio` | `cox_likelihood_ratio fit` | 全係数が 0 のモデルとの部分尤度比検定 |
| `fit.predict rows` | `predict_log_risk fit rows` | 訓練列の平均 `fit.origin` を基準とする対数相対リスク |
| `fit.predict_risk rows` | `predict_risk fit rows` | 上の値の指数 |
| `fit.baseline` | `cox_baseline fit` | 基準点の `times`、`cumulative_hazard`、`survival`。打ち切りのみの時点も含む |
| `fit.curve row` | `cox_curve fit row` | 新しい 1 行に対する `step_curve`。`SurvivalCurve` の計算を使える |

例の `[1,-1]` は他の条件が同じときに第 1 列を 1 増やし、第 2 列を 1 減らす対比。
`fit.coefficient_covariance` は元の列単位の係数の共分散行列。
`fit.linear_predictors` は訓練行の対数相対リスクで、`times.concordance_index events fit.linear_predictors`
による標本内の順位評価に使える。モデルを評価する際は、別の観測に対しても予測と評価を行う。

## 正定値行列と二次形式　`std::stats::matrix`

特異な行列や不定値の対称行列に対する計算は[固有値分解](spectral.md)を参照。

```yulang
use std::stats::methods::*

my a = [[4,2,2],[2,10,4],[2,4,6]]
my factor = a.factor_spd
my rhs = [8,16,12]
my solution = factor.solve rhs
say (solution,a.matvec solution)
say (factor.logdet,factor.quadratic rhs)
my rows = [[2,3],[3,6]]
say: rows.mahalanobis [0,0] [[4,0],[0,9]]
```

`MatrixStatistics` のメソッドは行列をドットの左に置く。各行は同じ長さの数値列で、
すべての値を有限とする。

| 関数 | 計算 |
| --- | --- |
| `matvec x y`、`matmul x y` | 行列と列ベクトルの積、行列同士の積 |
| `crossprod x`、`tcrossprod x` | XᵀX、XXᵀ |
| `weighted_crossprod w x` | 行ごとに非負の重みを付けた Xᵀdiag(w)X |
| `cholesky a` | A = LLᵀ の下三角行列 L。R の chol が返す上三角行列の転置 |
| `factor_spd a` | L を保持する `spd_factor`。`.lower` で L を取得できる |
| `solve_spd a b`、`inverse_spd a`、`logdet_spd a` | Ax = b の解、逆行列、行列式の自然対数 |
| `mahalanobis center covariance rows` | R と同じく各行のマハラノビス距離の二乗。例の結果は 2 と 6.25 |

同じ正定値行列を再利用する場合は `factor.solve b`、`factor.inverse`、
`factor.logdet` を使える。`factor.whiten b` は Lz = b の解、
`factor.quadratic b` は zᵀz = bᵀA⁻¹b。逆行列を明示的に作る必要はない。
分解では対角成分の平方根で規格化した後、対称性の差が 1e-12 を超える場合、
または対角の更新値が 1e-13 以下の場合に停止する。
