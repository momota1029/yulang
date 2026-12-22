# 自分の関数に曲線を当てはめる

## 非線形最小二乗法　`std::stats::nonlinear`

[飽和曲線の例](nonlinear.yu)で用いるモデルは `a x / (b + x)`。
高い入力値での上限 `a` と、その半分に達する入力値 `b` を一度に推定する。
関数の第 1 引数にはパラメータのリスト、第 2 引数には説明変数の 1 行が渡る。
定数項が必要なら関数の中に含める。

```yulang
use std::stats::methods::*

my curve b row = b[0]*row[0]/(b[1]+row[0])
my x = [[0.5],[1],[1.5],[2],[3],[5],[8],[12]]
my y = [1.9,3.2,4.4,4.7,6.1,7.3,7.9,8.8]
my fit = x.nls 60 [8.0,1.0] curve y
say fit.summary
if fit.converged:
    say: fit.predict [[4],[10]]
    say: fit.mean_interval 0.95 [[4],[10]]
```

`nls limit initial model rows y` は[数値微分](optimize.md)で各行の勾配を求める。
`nls_gradient limit initial model gradient rows y` なら勾配を返す関数を渡せる。
初期値と同じ順に偏微分を並べる。モデルの戻り値は実数、勾配は実数のリストである。
`weighted_nls` と `weighted_nls_gradient` は `limit` の次に正の相対精度 `weights` を取る。
独立な観測を仮定し、各行の残差分散を `σ² / weight` と置く。

```yulang
use std::stats::methods::*

my curve b row = b[0]*row[0]/(b[1]+row[0])
my gradient b row =
    my den = b[1]+row[0]
    [row[0]/den,-b[0]*row[0]/(den*den)]
my x = [[0.5],[1],[1.5],[2],[3],[5],[8],[12]]
my y = [1.9,3.2,4.4,4.7,6.1,7.3,7.9,8.8]
my w = [1,2,3,4,5,6,2,5]
my m = x.weighted_nls_gradient 80 w [8,1] curve gradient y
say m.summary
if m.converged:
    say: m.weighted_interval 0.95 [2,1] [[4],[10]]
```

### 計算と推論

- `NonlinearRegression` が関数と対応するメソッドを提供する。結果の `nonlinear_model` は
  `Predictor`、`CoefficientModel`、`FittedValues`、`LikelihoodFit` を実装する。
  `m.curve` は推定値で固定した `fitted_curve` で、1 行に対する `evaluate` と
  パラメータについての `sensitivity` を持つ。表示には `m.summary` を使う。
- ヤコビ行列の各列を尺度調整し、減衰項を追加した QR 分解で更新する。
  ステップの採用と減衰の強さは残差平方和の実際の減少と線形近似での減少を比べて決める。
  `rss` は重み付き残差平方和、`sigma` はこれを自由度で割った値の平方根。
  正規誤差の情報量規準では分散も 1 パラメータとして数える。残差平方和が 0 なら対数尤度を評価できない。
- `nls_vcov`（`m.vcov`）は推定値で線形化した係数の共分散行列。
  `nls_mean_interval`（`m.mean_interval`）は平均、`nls_prediction_interval`（`m.prediction_interval`）は
  重み 1 の新しい個別観測に対する区間を計算する。`nls_weighted_interval level weights m rows` は
  予測先の重みを明示する。いずれも点ごとの t 近似で、強い非線形性や小標本では精度が落ち得る。
- 制約のない局所探索なので、初期値を変えたときの結果と `converged` を確認する。
  数値微分を使うときは摂動した点も含めてモデルが定義されている必要がある。
  最終ヤコビ行列がランク不足なら推定を止める。
