# 状態推定・欠測・平滑化

## カルマンフィルタ　`std::stats::kalman`

[欠測を含む実行例](kalman.yu)。観測値が時点ごとに 1 個ある線形ガウスモデルを扱う。
初期分布は最初の観測の直前に指定する。分散は既知として与え、学習しない。

```yulang
use std::stats::methods::*

my x = [1,2,3,5,4,6]
my level = x.local_level 0 1 0.1 0.5
my trend = x.local_trend [0,1] [[2,0],[0,1]] 0.25 0.1 1
say level.filtered
say level.smooth.signal
say: trend.forecast_interval 0.95 3
```

- `local_level initial prior process noise xs` はランダムウォークする水準を推定する。
  初期平均の後に、初期分散、水準の変化の分散、観測誤差の分散を与える。
- `local_trend` は水準と傾きの 2 状態。次の水準は現在の水準と傾きの和に雑音を加え、
  傾きはランダムウォークする。初期平均ベクトル、初期共分散、水準と傾きの変化の各分散、
  観測誤差の分散を与える。
- `level_state` と `trend_state` は系列を除く同じ引数で `state_space` を作る。
  一般のモデルでは状態遷移行列 `transition`、過程雑音の係数行列 `shocks` = B、
  観測誤差の分散 `noise` を指定する。過程雑音の共分散は B Bᵀ。
  初期共分散 `prior` は正定値、観測誤差の分散は正とする。

```yulang
use std::stats::kalman::*
use std::stats::methods::*

my system = state_space {initial:[0,0],prior:[[1,0],[0,1]],
                          transition:[[1,0],[0,1]],shocks:[[0.1,0],[0,0.2]],noise:1}
my rows = [[1,2],[1,1],[1,3],[1,4]]
my data = {values:[2,3,0,6],present:[true,true,false,true]}
my fit = system.filter_missing rows data
say fit.indices
say fit.smooth.means
say: fit.forecast_design 0.9 [[1,5],[1,6]]
```

`kalman_filter system rows xs`（`system.filter`）は欠測なし、
`kalman_missing system rows col`（`system.filter_missing`）は
`numeric_column` と同じ `values` と `present` を受け取る。
`StateEstimation` で系列からも呼べる。観測の期待値は `rows` の各行とその時点の状態の内積。
`present` が偽なら更新と対数尤度の加算を飛ばし、時間だけ進める。

- 返り値 `kalman_result` の `predicted` と `filtered` は各観測の直前・直後の状態の平均。
  共分散は `prior_covariance i` と `filtered_covariance i` で得る。時点は 0 始まり。
  `predictions` と `variances` は欠測時点を含む一時点先の観測予測とその分散。
  `indices`、`standardized`（標準化した予測誤差）、`FittedValues` は観測のある行だけを含む。
- `continue_filter fit rows col` は続きの観測を処理する。
  返り値の添字、系列、対数尤度は追加分のみ。先頭からの対数尤度は各区間の和。
- `kalman_smooth fit`（`fit.smooth`）は後続の観測も使い、逆向きに状態を更新する。
  `smoothed_state` の `means` と `covariance i` が平滑化後の状態の平均と共分散。
  `signal` と `signal_variance` は観測誤差を含まない潜在信号の平均と分散。
  逆向きの更新には予測状態の正定値共分散が必要。
- 観測行が一定なら `Forecaster` の `forecast` と `state_interval level horizon fit`
  （`fit.forecast_interval`）を使える。観測行が変化する場合は
  `kalman_forecast level fit future`（`fit.forecast_design`）で将来の観測行を渡す。
  区間は観測誤差を含む点ごとの正規予測区間。
