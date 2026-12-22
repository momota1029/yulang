# 標本から分布を推定する

[分析の手順に戻る](README.md) ・ [待ち時間の例を実行する](fitting.yu) ・ [分布とのずれを調べる](gof.md)

## 連続分布の最尤推定　`std::stats::fitting`

待ち時間にガンマ分布とワイブル分布を当てはめる。推定した分布はそのまま分位点の計算や乱数生成に使える。

```yulang
use std::stats::methods::*

my waits = [0.6,0.9,1.5,2.8,6.5,5.0,4.7]
my g = waits.fit_gamma
my w = waits.fit_weibull
say: g.summary
say: [g.aic,w.aic].akaike_weights
say: g.ppf 0.95
say: g.interval 0.9
say: g.draw 19 3
```

ガンマ分布の形状は約 1.763、率は約 0.561。95% 分位点は約 7.76。
`interval 0.9` は当てはめた分布の中央 90% に当たる範囲で、パラメータの推定誤差は含まない。
`draw` に渡すのは種と件数。得られた `seed` を次の呼び出しに渡せる。

`std::stats::methods` の `DistributionFitting` を開くと `xs.fit_gamma` の形で、
`std::stats::fitting` を開くと `fit_gamma xs` の形で使える。
返り値の `distribution_fit` は `family`、`names`、`parameters`、`n`、`log_likelihood`、`law` を持つ。
`ContinuousLaw` を実装しているので `pdf`、`cdf`、`sf`、`ppf` を呼べる。
`between lo hi`、`truncated lo hi`、`location_scale mu scale` も利用できる。
`law` は関数を含むため、推定結果を表示するには `summary` を選ぶ。

| 関数 | `parameters` の順 | 標本の条件と推定方法 |
| --- | --- | --- |
| `fit_normal` | `mean`、`sd` | 平均と分母 n の標準偏差 |
| `fit_lognormal` | `meanlog`、`sdlog` | 正の値を自然対数に変換して正規分布を推定 |
| `fit_exponential` | `rate` | 非負で平均が正。率は平均の逆数 |
| `fit_laplace` | `location`、`scale` | 中央値と、中央値からの絶対偏差の平均 |
| `fit_uniform` | `low`、`high` | 最小値と最大値 |
| `fit_rayleigh` | `scale` | 正の値の二乗平均の半分の平方根 |
| `fit_pareto` | `shape`、`scale` | 正の値。下端を最小値に固定して形状を推定 |
| `fit_gamma` | `shape`、`rate` | 正の値。SciPy の `scale` は `1/rate` |
| `fit_inverse_gamma` | `shape`、`scale` | 正の値。逆数のガンマ分布を利用 |
| `fit_beta` | `alpha`、`beta` | 0 と 1 を含まない単位区間。両端は固定 |
| `fit_weibull` | `shape`、`scale` | 正の値。最小値型 |
| `fit_gumbel` | `location`、`scale` | 最大値型 |
| `fit_logistic` | `location`、`scale` | 位置と尺度を同時に推定 |
| `fit_loglogistic` | `shape`、`scale` | 正の値の自然対数にロジスティック分布を当てはめる |

有限な独立同分布の観測を想定し、欠損、打ち切り、重みは扱わない。
正の領域の分布には位置のずれを追加しない。空列、尺度が 0 になる定数列、
非有限の推定値、反復が収束しない場合はエラーになる。
`fit_exponential` は正の定数列にも使える。推定値と分布の計算は浮動小数点で行う。
観測の差が丸めの限界に近いと、得られた分布の分位点を元の単位で区別できないことがある。

### 同じ観測を使ったモデルを比較する

`InformationCriteria` から `aic`、`bic`、`aicc` を呼ぶ。
最大対数尤度を ℓ、推定するパラメータ数を k、観測数を n とすると、
AIC = 2k − 2ℓ、BIC = k log n − 2ℓ。`aicc` は AIC に 2k(k+1)/(n−k−1) を加える。
この補正は n > k+1 の場合だけ定義し、どの分布でも小標本の偏りが消えるわけではない。
`summary` は AIC、BIC を含む。`akaike_weights` は最小の AIC との差 Δ から
exp(−Δ/2) を求め、その和で割る。例の重みは約 0.484 と 0.516 で、二つの候補は近い。

自作型にも `LikelihoodFit` を実装できる。観測の単位、目的変数、尤度に含める定数をそろえて比較する。
変換後の尤度を使うときは変数変換の補正が必要になる。

```yulang
use std::stats::fitting::*
use std::stats::methods::*

struct assessment {n:int, k:int, ll:float} with:
    impl LikelihoodFit:
        pub m.sample_count = m.n
        pub m.parameter_count = m.k
        pub m.maximized_loglik = m.ll

my m = assessment {n:20, k:3, ll:-10}
say (m.aic, m.bic, m.aicc)
```

## 推定も含めて適合度を調べる　`std::stats::gof`

同じ標本で分布を推定してから、母数を既知とする KS 検定の p 値を使うと、推定による影響を見落とす。
`parametric_gof seed repetitions estimate discrepancy xs` は推定済みの分布から元の標本と同数を生成し、
標本ごとに分布を推定し直してから、ずれを測る。

```yulang
use std::stats::methods::*
use std::stats::fitting::*
use std::stats::gof::*

my waits = [0.6,0.9,1.5,2.8,6.5,5.0,4.7]
my check = waits.parametric_gof 19 19 fit_exponential ks_statistic
say (check.statistic, check.p_value, check.extreme, check.seed)
say: waits.lilliefors 19 9
```

- `estimate` は標本を受け取り、`ContinuousLaw` を実装した値を返す関数。
  `discrepancy` は分布、標本の順で引数を受け取り、有限で非負の統計量を返す。
  `ks_statistic`、`cvm_statistic`、`anderson_statistic` から選べる。
  端点で累積確率や上側確率が 0 となる場合、最後の統計量は無限大になるため使えない。
- `values` は各回の統計量。`extreme` は観測値以上の回数で、相対差が機械イプシロンの
  100 倍以内なら同点に含める。B 回の反復で p 値は (`extreme`+1)/(B+1)。
  例では 19 回のうち 15 回が該当し、p 値は 0.8。実演用の少ない反復では値が粗い。
  反復数を増やしてシミュレーションによるばらつきも確認する。再推定に失敗すると処理を止める。
- `lilliefors seed repetitions xs` は平均と分散が未知の正規分布を対象とし、
  KS 統計量の p 値を同じ方法で近似する。3 件以上が必要。標準偏差は分母 n−1 の分散の平方根を用いる。
  `fit_normal` と `ks_statistic` の組み合わせは分母 n となる。
