# ARIMA による予測

## 条件付き平方和法　`std::stats::arima`

[シミュレーションから次数選択まで](arima.yu)。
等間隔で欠測のない 1 変量を、古い時点から順に与える。
`arima_fit p d q xs` は `d` 階差分を取った系列について、自己回帰 `p` 次、
移動平均 `q` 次のモデルを求める。`d` は 0、1、2 に対応する。

```yulang
use std::stats::arima::*
use std::stats::methods::*

my series = (simulate_arma 123 80 30 [0.5] [0.2] 0 1).values
my m = series.arima_fit 1 0 1
say m.summary
say: m.forecast_interval 0.95 4
say: m.residuals.ljung_box 8 2
```

差分後の系列を `x`、その平均を μ とし、
`x[t] - μ = Σ φ[j] (x[t-j] - μ) + e[t] + Σ θ[j] e[t-j]`
を使う。係数 `ar` と `ma` はラグ 1 から順に並ぶ。移動平均の符号は加算。
`arima_css limit p d q include_mean xs` で平均の有無を選べる。
`arima_fit` は上限 100 回、`d` が 0 なら平均を推定し、それ以外では平均を 0 とする。
1 階差分で平均を推定した場合の `location` は元の系列のドリフト。

```yulang
use std::stats::methods::*

my y = [0,1,4,5,8]
my drift = y.arima_css 50 0 1 0 true
say drift.location
say: drift.forecast 3
say: (y.arima_fit 0 1 0).forecast_interval 0.9 3
```

- `arma_innovations ar ma mu xs` は差分済みの系列で最初の `p` 個を条件とし、
  それより前と条件区間の誤差を 0 として以降の残差を返す。
  `arma_response ar ma innovations` は初期値と平均が 0 の応答、
  `arma_impulse ar ma horizon` はラグ 0 から `horizon` 個のインパルス応答を返す。
  `simulate_arma seed n warmup ar ma mu sigma` は正規乱数で発生させた冒頭の
  `warmup` 個を除き、系列 `values` と続きの `seed` を返す。
- `ar_stationary` と `ma_invertible` は反射係数で定常性と可逆性を判定する。
  推定はこの領域内で、誤差の再帰を微分した減衰付き Gauss–Newton 法を使う。
  全係数 0 から開始する局所探索であり、収束や一意な最小解は保証しない。
  `converged` が偽のままなら予測と情報量規準を拒否する。
- `arima_model` は `Forecaster`、`FittedValues`、`LikelihoodFit` に対応する。
  `start` は元の系列で最初に評価した添字、`observed` と `fitted` はそこからの元の尺度の値。
  `sigma` は残差の二乗平均平方根。`log_likelihood` は初期値を条件とした正規対数尤度。
  `forecast_arima`（`m.forecast`）は将来の誤差を 0 として差分を戻す。
  `arima_interval`（`m.forecast_interval`）はインパルス応答から将来の予測誤差を計算する。
  正規分布を仮定した時点ごとの区間で、パラメータ推定の誤差を含めない。
- `select_arima max_p d max_q xs` は差分の次数を固定し、
  `p` と `q` をそれぞれ 0 から指定上限まで動かす。全候補で差分後の先頭 `max_p` 点を
  条件とするため、単独の `arima_fit` と異なる推定値になることがある。
  `orders` と `aicc` は同じ順で、`model` が最小のもの。未収束の候補は `skipped` に入る。
  `ArimaAnalysis` が系列や係数列を左に取るメソッドを提供する。
