# 繰り返し測定で切片と傾きがともに変わるとき

## ランダム係数の組　`std::stats::random_coefficients`

[5 人の測定例](random_coefficients.yu)では、全体の直線に個人ごとの切片と傾きのずれを加える。
二つのずれが一緒に大きくなるかどうかも推定できる。どちらか一方だけを推定する場合は
[ランダム係数が一つのモデル](mixed.md)を使う。

```yulang
use std::stats::methods::*

my ids = [1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5]
my time = [0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3,0,1,2,3]
my x = time.map: \v -> [v]
my y = [5,8,8,11,9,12,17,18,1,3,4,8,2,7,10,12,6,6,7,8]
my m = x.random_intercept_slope ids time y
say m.summary
if m.converged:
    say: m.predict_random [1,99] [2,2] [[2],[2]]
    say: m.random_interval 0.95 [1,99] [2,2] [[2],[2]]
```

- `random_intercept_slope ids loading rows y` は制限最尤法（REML）、
  `random_intercept_slope_ml` は最尤法（ML）。`ids` は整数の群 ID、`loading` はランダムな傾きに掛ける変数。
  `rows` は固定効果の説明変数。切片を自動で加える。時間に平均的な傾きがあるなら上の例のように
  `rows` にも時間を入れる。測定回数や時点が人ごとに異なっていてもよい。
- `independent_intercept_slope` と `independent_intercept_slope_ml` はそれぞれ REML と ML で
  共分散を 0 に固定する。この場合は時間の原点を変えると仮定も変わる。
  4 関数を `MixedRegression` からも呼び出せる。
- 結果の `random_pair_model` は `Predictor`、`CoefficientModel`、`FittedValues`、`LikelihoodFit` に対応する。
  `coefficients`、`stderr`、`pair_vcov`（`m.vcov`）は固定効果を対象とする。
  `sigma` は残差標準偏差。`random_covariance` は群間の分散共分散行列で、行と列は切片、傾きの順。
  `levels` は初出順の群 ID、`random` はその順に並んだ切片と傾きの条件付き平均。
  `pair_conditional_covariance index m`（`m.conditional_covariance index`）は
  0 始まりの群の位置を取り、固定効果と分散成分を推定値に置いた条件付き共分散を返す。
- 集団平均の推定には `m.predict` と `pair_mean_interval`（`m.mean_interval`）を使う。
  `predict_pairs ids loading m rows`（`m.predict_random`）は既知の群に推定したずれを加え、
  未知の群では集団平均を返す。`pair_interval level ids loading m rows`（`m.random_interval`）は
  将来の個別観測に対する点ごとの正規近似区間。既知の群では群効果の推定と固定効果の推定の関係を考慮し、
  未知の群では群間の分散を加える。分散成分の推定誤差は含まない。

### 推定の条件と診断

独立な群、正規分布の群効果と独立同分散の正規誤差を仮定する。3 群以上、
少なくとも 2 群で群内の説明変数に変動があり、群ごとの切片と傾きだけでは説明できない方向が
標本に残ることを要する。固定効果を除いた自由度は 4 以上とする。

群ごとに最大 2 方向へ射影し、それと直交する部分の QR 分解を再利用する。
残差分散に対する相対共分散を三角因子で表し、固定効果と残差分散を消去した尤度を
解析的な勾配と BFGS で最適化する。分散を両方 0 にした場合も評価する。
`converged` は探索と分散成分のスコアの検査結果で、大域的な最適性は保証しない。
`singular` が真なら共分散が低ランクの境界にある。群数、観測時点の広がりや固定効果との重なりを点検する。
固定効果の異なるモデルを尤度で比較する場合は、同じ標本で ML を使う。
