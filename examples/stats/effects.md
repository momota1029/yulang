# 群の比較と効果量

## 群の組合せ　`std::stats::posthoc`

```yulang
use std::stats::methods::*
use std::stats::infer::*

my groups = [[3,5,5,8],[7,7,12,15],[15,18,19,21]]
my result = groups.pairwise welch_t
say (result.first, result.second, result.estimate)
say (result.p_value, result.p_value.holm)
say: groups.dunn_test.p_value.benjamini_hochberg
```

組合せは入力の群番号を使い、0 始まりで (0,1), (0,2), …, (1,2), … の順。
差の向きは `first` から `second` を引く。`estimate`、`statistic`、`p_value` は
組合せごとに並ぶ。各検定で得た p 値をそのまま返すので、調整方法を後から選べる。

| 呼び出し | 推定量と検定統計量 |
| --- | --- |
| `pairwise welch_t groups` | 2 群の平均差と Welch の t。各組で分散と自由度を推定 |
| `pairwise pooled_t groups` | 2 群だけで等分散を仮定した平均差と t |
| `pairwise paired_t groups` | 同じ位置の観測が対応する場合の平均差と対応のある t |
| `pairwise_common_t groups` | 全群で共通の残差分散を推定した平均差と t。R の `pairwise.t.test(pool.sd=TRUE)` に対応 |
| `pairwise_mann_whitney groups` | 組ごとに順位を付けた Cliff の δ と U。連続性補正なしの両側正規近似 |
| `dunn_test groups` | 全群を通した平均順位の差と z。同順位には平均順位を使い、その標本分散で補正 |

`pairwise` の第 1 引数には 2 列を受け取り `estimate`、`statistic`、`p_value` を
含むレコードを返す関数を渡せる。対応のある検定では、対象の並びと欠損の除外を全列で揃える。

群平均の差を同時信頼区間とともに求める場合は [Tukey 法と Games–Howell 法](comparisons.md) を参照。

### 調整方法の追加　`std::stats::adjust`

`sidak` は各 p 値に 1 − (1 − p)ᵐ を適用する。`holm_sidak` は小さい p 値から
残りの検定数に応じて段階的に適用する。独立性など、それぞれの前提を確認して使う。
`hommel` は Simes 検定による閉検定で、検定数 m に対して時間は O(m²)、補助領域は O(m)。
いずれも入力の順で返す。既存の [調整方法](README.md)も参照。

## 効果量と信頼区間　`std::stats::effects`

```yulang
use std::stats::methods::*

my x = [4,5,4,7,8]
my y = [3,4,6,2,6]
my test = x.welch_t y
say (x.hedges_g y, x.cliffs_delta y)
say: test.tost (-2) 2
say: test.t_interval 0.90
say: x.variance_ratio_interval 0.95 y
```

- `hedges_g` は独立 2 群のプールした標準偏差を用いた Cohen の d にガンマ関数による
  小標本補正をかける。`cohens_dz` は対応差の平均を対応差の標本標準偏差で割る。
- `cliffs_delta` は全組合せのうち左が大きい割合から右が大きい割合を引く。
  全て同値なら 0。`anova_effects groups` の `eta_squared` は群間平方和の全平方和に対する比。
  `omega_squared` は残差平均平方 `mse` を使った補正値で、負の値もそのまま返す。
- `cramers_v table` は連続性補正なしの χ² から Cramér の V を求める。
  `contingency_residuals table` は独立の下での期待度数 `expected`、Pearson 残差 `residuals`、
  行・列周辺比率で標準化した残差 `standardized` を返す。度数表の各行と各列に正の合計が必要。
- `tost lower upper result` はあらかじめ指定した同等性の下限・上限について
  `t_test`、`paired_t`、`welch_t`、`pooled_t` の推定量・標準誤差・自由度を用いる。
  2 つの片側検定の p 値 `p_lower` と `p_upper` の大きい方が `p_value`。
  有意水準 5% での同等性判定には、同じ推定量の両側 90% 信頼区間も対応する。
- `variance_interval level xs` は正規標本の分散、`variance_ratio_interval level xs ys` は
  独立な正規標本の分散比。`poisson_interval level count exposure` はポアソン件数と
  正の観測量から単位観測量あたりの発生率と Garwood 区間を返す。件数 0 の下限は 0。

## 成功数と試行数　`std::stats::methods`

```yulang
use std::stats::methods::*

my a = [true,false,false,true,false,true,true,false]
my b = counted_trials 7 18
say (a.successes, a.trials)
say: a.wilson_interval 0.95
say: a.proportion_test b
say: a.proportion_difference_interval 0.95 b
say: a.risk_ratio_interval 0.95 b
```

`TrialCounts` は `successes` と `trials` を整数で返す role。真偽値列では `true` を成功とし、
集計済みなら `counted_trials hits total` で `trial_sample` を作る。自作の型にも
`impl TrialCounts` を書ける。`Proportions` のメソッドはこの 2 操作を使い、
`binomial_interval` と `binomial_test` も呼べる。

独立 2 群の関数形はすべて `level k1 n1 k2 n2` の順。k は成功数、n は失敗を含む総試行数。
戻り値は `estimate`、`lower`、`upper`。

| 関数 | 定義と境界 |
| --- | --- |
| `proportion_difference_interval` | 比率差 p₁ − p₂。各群の Wilson 区間を使う Newcombe 法。成功数 0 にも対応 |
| `risk_ratio_interval` | 比率の比 p₁ / p₂。対数尺度の正規近似。両群に成功が必要 |
| `odds_ratio_interval` | オッズの比。対数尺度の正規近似。両群に成功と失敗が必要 |

ゼロ度数に一律の補正は加えない。小標本の分割表の検定には `fisher_exact` もある。
[まとめて実行する例](effects.yu)を参照。
