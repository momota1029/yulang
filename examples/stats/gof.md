# 標本と分布の比較

[分析の手順に戻る](README.md) ・ [一様分布との比較を実行する](gof.yu)

## 分位点と経験分布の比較　`std::stats::gof`

`std::stats::methods` の `DistributionChecks` を開くと標本から呼び出せる。
分布には [`ContinuousLaw`](README.md) を実装した値を渡す。
次の例では母分布が事前に指定されている。

```yulang
use std::stats::laws::*
use std::stats::methods::*

my law = uniform 0 1
my x = [0.1,0.3,0.35,0.6,0.75]
my fit = x.ks_one_sample law
say (fit.statistic, fit.p_value, fit.location, fit.sign)
say (fit.exact, fit.ties)
say: x.cdf_distances law
```

`ks_one_sample law xs` は両側の 1 標本 Kolmogorov–Smirnov 検定。
小さい順に並べた i 番目の値を xᵢ、指定した累積分布関数を F とする。i は 1 から数える。
`plus` は i/n − F(xᵢ) の最大値、`minus` は F(xᵢ) − (i−1)/n の最大値。
大きい方が `statistic`。`location` はその観測値、`sign` は `plus` 側で 1、`minus` 側で −1。
同点は `plus` 側を優先し、各側では最初の位置を取る。例では観測値 0.35 の直後に
経験分布が 0.6 となり、ずれは 0.25、p 値は 0.8446 となる。

- 連続分布からの独立な標本で、パラメータがあらかじめ指定されている場合を想定する。
  同じ標本で平均や分散を推定してから当てはめたとき、この検定の p 値は使えない。
  [`parametric_gof` と `lilliefors`](fitting.md) では再推定を含むシミュレーションを行う。
- 同値のない n < 100 の場合は `exact` が真で、有限標本分布を浮動小数で評価する。
  それ以外では `kolmogorov_sf z` に z = √n × 統計量を渡して漸近的な上側確率を求める。
  同じ観測値がある場合は `ties` が真。丸めや離散値が多いと連続分布の仮定に注意を要する。
- 統計量だけが手元にあるときは `ks_finite_sf n d` で有限標本の上側確率を求められる。
  1 ≤ n ≤ 1000、0 ≤ d ≤ 1。小標本用で、最悪の場合は O(n³) 時間、作業領域は O(n)。
  2 標本の比較は [`ks_two_sample`](README.md) を使う。
- `cdf_distances law xs` は上記の `plus`、`minus`、`ks` に加えて、両側の和 `kuiper`、
  `cramer_von_mises`、`anderson_darling` を返す。後者の二つは補正なしの統計量。
  端点の累積確率または上側確率が 0 なら Anderson–Darling 統計量は正の無限大になる。

### 作図用の座標

```yulang
use std::stats::methods::*
use std::stats::laws::*
use std::stats::gof::*

my x = [2,1,1,5,3,2]
my qq = x.qq_normal
say (qq.theoretical, qq.sample)
say: x.qq_plot (student_t 4)
say: x.pp_plot (exponential_dist 0.5)
say: x.qq_samples (ppoints 4) [1,4,6,9]
```

- `plotting_positions a n` は (i−a)/(n+1−2a) の列。0 ≤ a < 1、n = 0 は空列。
  `ppoints n` は n ≤ 10 のとき a = 3/8、それ以外では a = 1/2 を選ぶ。
- `qq_plot law xs` は確率 `probabilities` と、その確率での理論分位点 `theoretical`、
  昇順の観測値 `sample` を返す。`qq_normal xs` は標準正規分布との比較。
- `pp_plot law xs` は同じ `sample` 上の理論累積確率 `theoretical` と `ppoints` から
  得た `empirical` を返す。これらは点の描画位置であり、KS 統計量には各段差の両端を使う。
- `qq_samples ps xs ys` は指定した確率 `ps` で、標本ごとの分位点 `left`、`right` を
  `quantiles` と同じ線形補間で求める。標本の長さは異なってよい。

## 平均と分散が未知の場合の正規性検定　`std::stats::normality`

```yulang
use std::stats::methods::*

my x = [1,3,4,2,5,9,5,4,2,1]
say: x.shapiro_wilk
say: x.shapiro_francia
say: x.normal_test
say: x.anderson_normal
say: x.cvm_normal
```

いずれも独立な実数標本を対象とし、定数列や非有限値を含む入力は拒否する。
`statistic` が統計量、`p_value` が正規分布の下での p 値。標本数を n とする。

| 関数 | 標本数 | 調べる性質 |
| --- | --- | --- |
| `shapiro_wilk xs` | 3〜5000 | 順序統計量の重み付き和による W。n = 3 は正確な分布、以降は Royston の近似 |
| `shapiro_francia xs` | 5〜5000 | 正規分位点との相関の二乗 W′ と近似 p 値 |
| `skew_test xs` | 8 以上 | 歪度を変換した z 値の両側検定。歪度 0 なら z = 0 |
| `kurtosis_test xs` | 5 以上 | 尖度を変換した z 値の両側検定 |
| `normal_test xs` | 8 以上 | D’Agostino–Pearson 検定。`skew_z` と `kurtosis_z` の二乗和を自由度 2 のカイ二乗分布と比較 |
| `anderson_normal xs` | 8 以上 | 分布の裾を重く見る Anderson–Darling 検定 |
| `cvm_normal xs` | 8 以上 | 累積確率の二乗偏差を使う Cramér–von Mises 検定 |

最後の二つでは標本平均と標本標準偏差を使い、補正前の統計量と補正後の `adjusted` を返す。
補正後の値で p 値を近似する。`capped` が真のときは近似範囲を超えており、`p_value` は
報告上の下限（順に `3.7e-24`、`7.37e-10`）を示す。小標本では検出力も近似精度も限られる。
特に尖度を使う検定は n が 20 以下のとき解釈に注意し、Q–Q 図と併せて確認する。
