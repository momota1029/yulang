# 群ごとの変動を推定する

## 線形混合効果モデル　`std::stats::mixed`

[実行例](mixed.yu)。各観測を「切片を含む固定効果の予測値 + 群固有の係数 × 既知の値 + 残差」
に分ける。群の係数は平均 0 の独立な正規分布、残差は独立な等分散の正規分布を仮定する。
固定効果の切片は自動。群番号は行の順に並べ、同じ群の行が連続する必要はない。

```yulang
use std::stats::methods::*

my g = ["a","b","c","b","a","c","c","b","a"]
my y = [1,4,8,6,3,7,9,5,2]
my rows = [[],[],[],[],[],[],[],[],[]]
my fit = rows.random_intercept g y
say fit.summary
say (fit.levels, fit.random, fit.intraclass_correlation)
say: fit.group_interval 0.95 ["a","new"] [[],[]]
```

- `random_intercept groups rows y` は群別に切片を変える。`intraclass_correlation` は
  群間分散を群間分散と残差分散の和で割った級内相関係数。
- `random_slope groups loadings rows y` は `loadings` に与えた列の係数だけを群別に変える。
  全体の傾きも推定する場合はその列を `rows` にも含める。
  ランダム効果は 1 群に 1 係数で、切片と傾きの同時変動や入れ子の群には対応しない。
- 上の 2 関数は制限付き最尤法（REML）。`random_intercept_ml`、`random_slope_ml` は最尤法（ML）。
  `MixedRegression` のメソッドは行列を左に置く。少なくとも 2 群、反復を含む標本と
  2 以上の残差自由度が必要。どの群でも `loadings` の二乗和が正であること。
- 返り値 `mixed_model` は `CoefficientModel`、`FittedValues`、`Predictor`、`LikelihoodFit` に対応する。
  `coefficients` と `stderr` は固定効果、`sigma` と `random_sd` は残差と群間の標準偏差。
  `levels` の順に `random` に群別の予測値（BLUP）、`random_stderr` に固定効果を既知とした
  条件付き標準偏差が入る。`mixed_vcov`（`m.vcov`）は推定した分散を用いた固定効果の共分散。
  `m.wald_table` は正規近似を使い、少数群での自由度補正は行わない。
- `log_likelihood` は各推定法の対数尤度。固定効果が異なるモデルを比較するときは同一の標本で ML を使う。
  AIC・BIC のパラメータ数は固定効果の個数 + 2、BIC の標本数は ML で行数、REML で残差自由度。

### 予測の対象を選ぶ

```yulang
use std::stats::methods::*

my group = ["A","A","A","B","B","B","C","C","C","D","D","D"]
my z = [1,2,3,1,2,3,1,2,3,1,2,3]
my x = z.map: \v -> [v]
my m = x.random_slope group z [2,3,3,4,8,11,6,9,15,1,3,4]
say: m.mean_interval 0.95 [[2],[2]]
say: m.random_interval 0.95 ["B","E"] [2,2] [[2],[2]]
```

`predict` は固定効果のみ。`population_interval`（`m.mean_interval`）は母平均の点ごとの区間。
`predict_groups` と `group_interval` はランダム切片のモデル用で、予測先の群を指定する。
`predict_random` と `random_interval` はさらに予測先の `loadings` を渡す。
既知の群には推定した効果を加え、未知の群には平均 0 を使う。
後者 2 種の区間は新しい観測の予測区間で、残差の分散と群効果の予測誤差を含める。
分散成分の推定誤差を含めない正規近似。学習時の `population` は固定効果のみ、
`fitted` と `fitted_pairs` は群効果を含む。

計算では群ごとにランダム効果の列方向と直交方向に分解し、直交方向の QR 分解を再利用する。
分散比の 0 と、正の対数格子（4 倍刻み 24 点）でスコアが極大に対応する向きに符号を変えた
区間の根を比較する。`summary.boundary` が真なら分散比は 0。
狭い局所解を見落とす可能性があり、探索上端でさらに尤度が高い場合は停止する。
