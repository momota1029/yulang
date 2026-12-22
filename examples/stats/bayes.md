# 観測を加えて予測する

[実行例](bayes.yu) ・ [統計ガイド](README.md)

## 共役な事前分布と更新　`std::stats::bayes`

`.update` は新しいモデルを返す。更新前と後の推定値を同時に参照できる。
例えば 4 回中 3 回の成功に続いて、10 回中 6 回の成功を観測する。

```yulang
use std::stats::bayes::*
use std::stats::methods::*

my prior = beta_prior 1 1
my first = [true,false,true,true].beta_update prior
my post = first.update 6 10
say (prior.mean,first.mean,post.mean)
say: post.interval 0.95
say: (post.predictive 10).interval 0.95
```

成功確率の事後平均は 10/16。最初の区間はこの確率の等裾信用区間。
次の区間は、今後 10 回中の成功数の予測区間。離散分布では両端の分位点を含むため、
区間の確率は指定した水準より大きくなることがある。

| 事前分布と型 | 観測を加える関数 | 予測するもの |
| --- | --- | --- |
| `beta_prior a b` → `beta_model` | `beta_update m hits n`、`m.update hits n` | `m.predictive n` で次の n 回の成功数（ベータ二項） |
| `gamma_prior shape rate` → `gamma_model` | `gamma_update m count exposure`、`m.update count exposure` | `m.predictive exposure` で指定した観測量に対する件数（負の二項） |
| `normal_prior mu sigma noise` → `normal_model` | `normal_update m xs`、`m.update xs` | `m.predictive` で次の観測値（正規） |

上の 3 型は `ContinuousLaw` を実装し、未知の成功確率・発生率・母平均について
`.pdf`、`.cdf`、`.sf`、`.ppf`、`.between`、`.interval`、`.draw` と `.mean`、`.summary` を使える。
`rate` は尺度の逆数。`exposure` は正の観測量で、例えば単位時間あたりの発生率を扱うなら観測時間を渡す。
`sigma` は母平均の事前標準偏差、`noise` は既知の観測標準偏差。正規モデルの空の観測列は更新前の値を返す。

```yulang
use std::stats::bayes::*

my rate = (gamma_prior 2 1).update 7 8
say rate.mean
say: (rate.predictive 3).sf 4
my x = [3,7,6,8,2]
my joint = (normal_inverse_gamma 0 1 2 2).update x
say: joint.mean_law.interval 0.95
say: joint.variance_law.interval 0.95
say: joint.predictive.interval 0.95
```

観測の母分散 v も未知なら `normal_inverse_gamma mu strength shape scale` を使う。
v は逆ガンマ分布、v が与えられたときの母平均は平均 mu、分散 v/strength の正規分布に従う。
`normal_inverse_gamma_model` を `normal_inverse_gamma_update m xs` または `m.update xs` で更新する。
`.summary` はパラメータを、`.mean_law` と `.variance_law` は各母数の周辺分布を返す。
母平均の周辺分布と次の観測の予測分布は、尺度の異なる t 分布になる。

### カテゴリごとの確率

```yulang
use std::stats::bayes::*

my model = (dirichlet_prior [1,1,1]).update [2,1,7]
say model.mean
say: (model.marginal 2).interval 0.9
say: model.predictive.pmf 2
say: (model.predictive_counts 12 2).interval 0.9
say: ddirichlet_multinomial model.alpha [1,1,10]
```

`dirichlet_prior alpha` は 2 個以上の正の濃度を受け取り `dirichlet_model` を返す。
`dirichlet_update m counts` と `m.update counts` は同じ順序の非負の件数を加える。
`.mean` は確率の事後平均の列、`.summary` は濃度の列と合計、平均。
`.marginal i` は 0 から数えた i 番目の確率のベータ分布、`.predictive` は次の 1 回の
カテゴリ分布、`.predictive_counts n i` は次の n 回中でそのカテゴリに入る件数の分布。

| 目的 | 確率密度・確率質量 | その自然対数 |
| --- | --- | --- |
| 確率ベクトルの密度 | `ddirichlet alpha ps` | `dirichlet_logpdf alpha ps`、`m.logpdf ps` |
| 確率が既知のときの件数 | `dmultinom ps counts` | `multinomial_logpmf ps counts` |
| 確率を積分したときの件数 | `ddirichlet_multinomial alpha counts` | `dirichlet_multinomial_logpmf alpha counts` |

`ps` の和は 1（許容差 1e-10）。ディリクレ密度は成分がすべて正の内点で評価する。
多項分布の確率には 0 も使える。試行数は件数の合計で決まる。

- `rdirichlet seed n alpha` と `m.draw seed n` は確率ベクトルを n 本生成する。
- `rmultinom seed n trials weights` は各行の合計が trials の件数ベクトルを n 本生成する。
  非負の重みを正規化する。1 カテゴリだけなら全件がそこに入る。
- 戻り値の `.values` が各行、`.seed` は続きの生成に使う乱数状態。
  小さな濃度では、生成した確率が浮動小数点で 0 に丸まることがある。

`std::stats::methods` の `BayesianInference` を通じて、`TrialCounts` を実装した値から
`flags.beta_update prior` を使える。他の列にも `xs.normal_update prior`、
`xs.normal_inverse_gamma_update prior`、`counts.dirichlet_update prior`、
`counts.dmultinom ps`、`weights.rmultinom seed n trials` などを用意している。
