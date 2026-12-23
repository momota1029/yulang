# 共分散の推定と平均ベクトルの検定

[分析の手順に戻る](README.md) ・ [実行例](covariance.yu)

## 共分散と偏相関　`std::stats::covariance`

`std::stats::methods` の `CovarianceAnalysis` では、観測を行、変量を列に並べた行列を使う。
`rows.covariance_matrix` は分母を `n-1` とする標本共分散、
`rows.empirical_covariance` は分母を `n` とする最尤推定の共分散。
`s.cov_to_cor` は分散が正の共分散行列 `s` を相関行列に変換する。

```yulang
use std::stats::methods::*

my x = [[1,2,1],[3,3,2],[2,6,2],[5,4,3],[7,8,6],[0,4,1]]
say: x.correlation_matrix
say: x.precision_matrix
say: x.partial_correlations
```

`precision_matrix` は標本共分散の逆行列。`partial_correlations` の非対角成分は
残りの全列を調整した偏相関で、精度行列 P の `-P[i,j]/sqrt(P[i,i]*P[j,j])` に等しい。
どちらも標本共分散が正定値であることを要する。

### 列の数が多いとき

`s.shrunk_covariance w` は `s` と「対角が分散の平均で他は 0」の行列を
重み `1-w` と `w` で足し合わせる。`w` は 0 以上 1 以下。
`rows.ledoit_wolf` と `rows.oas` は分母 `n` の共分散をもとにこの重みを推定し、
列平均 `location`、推定後の `covariance`、重み `shrinkage` を返す。

```yulang
use std::stats::methods::*

my data = [[1,2,3,4],[0,2,1,4],[2,4,3,2]]
my fitted = data.oas
say (fitted.shrinkage, fitted.covariance)
say: data.mahalanobis fitted.location fitted.covariance
```

観測数が列数を下回っても、正の重みと正の平均分散があれば縮小後の行列は正定値になる。
すべての行が同じ場合は縮小後も零行列となる。変量の単位を変えると結果が変わるため、
単位をそろえたい場合は訓練時の [z_scaler](features.md) を先に使う。

### Hotelling の T²

```yulang
use std::stats::methods::*

my x = [[1,2],[3,3],[2,6],[5,4],[7,8],[0,4]]
my y = [[1,3],[3,4],[2,3],[3,6],[5,8],[1,4]]
my fit = x.hotelling_test [1,3]
say (fit.t_squared, fit.statistic, fit.df1, fit.df2, fit.p_value)
say: fit.hotelling_region 0.95
say: fit.hotelling_contrast 0.95 [1,-1]
say: x.paired_hotelling y
say: x.two_sample_hotelling y
```

`hotelling_test target rows` は平均ベクトルが `target` と等しいという仮説、
`paired_hotelling x y` は行ごとの差 `x-y` の平均がゼロという仮説を検定する。
`two_sample_hotelling x y` は独立な 2 標本の母平均ベクトルの差を、共分散が共通という
仮定の下で検定する。独立な観測と多変量正規性を仮定し、対応ありの場合は差に適用する。

結果の `estimate` は推定した平均または平均差、`covariance` はその推定量の共分散。
`t_squared` が T²、`statistic` は F 統計量、`df1` と `df2` が自由度。
`hotelling_region` は信頼楕円体を各軸に射影した同時信頼区間を返す。
`hotelling_contrast` は同じ楕円体を指定した方向に射影する。
上の `[1,-1]` なら 2 変量の平均の差の区間となる。
分散の推定に必要な自由度が足りない場合や共分散が特異な場合、これらの検定は停止する。

## 相対重みと反復回数　`std::stats::weights`

値 `[1,3,5]` に `[1,2,1]` を付ける例で、同じ平均 3 に対する分散を比べる。
中央の 3 を 2 回測ったデータなら、`frequency_variance` が展開後の `[1,3,3,5]` の標本分散と一致する。

```yulang
use std::stats::methods::*

my x = [1,3,5]
my w = [1.0,2.0,1.0]
my counts = [1,2,1]
say (x.weighted_pvariance w, x.weighted_variance w)
say (x.frequency_variance counts, [1,3,3,5].variance)
```

重みの合計を `W` とする。いずれも平均は `sum(wᵢ xᵢ) / W` で、偏差の積に重みを掛けて足す。
[NumPy の `cov`](https://numpy.org/doc/stable/reference/generated/numpy.cov.html) と
[R の `cov.wt`](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/cov.wt.html) に対応する設定を示す。

| 重みの意味 | 分母 | 上の例の分散 | 関数 |
| --- | --- | --- | --- |
| 確率に比例する重み。`aweights` の `ddof=0`、`cov.wt` の ML | `W` | 2 | `weighted_pvariance w x`、`weighted_psd w x`、`weighted_pcovariance w x y` |
| 観測ごとの相対重み。`aweights` の `ddof=1`、`cov.wt` の既定 | `W − sum(wᵢ²) / W` | 3.2 | `weighted_variance w x`、`weighted_sd w x`、`weighted_covariance w x y` |
| 反復回数。`fweights` の `ddof=1` | `W − 1` | 8/3 | `frequency_variance counts x`、`frequency_sd counts x`、`frequency_covariance counts x y` |

`weighted_mean` と `weighted_pvariance` は `std::stats::*` から使える。
表のほかの関数と `weighted_pearson w x y` は `std::stats::weights::*` から使える。
[メソッド](README.md)は `Statistics` と `WeightedStatistics` にある。
相対重みを同じ正数倍にしても、分散・共分散・相関は変わらない。
反復回数を変えると標本数が変わる。調査の層化やクラスター抽出に伴う分散推定は別途必要になる。

- `w` には有限で非負の数を、`counts` には非負の整数を渡す。長さは観測数に合わせる。
  重み 0 の行も入力値は有限である必要がある。重み付きの積には寄与しない。
- `W` は正とする。相対重みの補正には正の重みが 2 個以上、反復回数の補正には合計 2 回以上が必要。
  `weighted_pearson` は正の重みの行でどちらかの列が一定だと停止する。
- `weighted_mean` と `weighted_pvariance` は通常、重みを正規化して補償和を使う。
  極端な重みの差があるときは、入力の `float` を共通の単位で整数に直して積を集計する。
  `weighted_mean` は大きな打ち消しにも同じ手順を使う。`std::stats::weights` の補正や相関も
  整数で積を集計する。最終結果は `float` で、分散が表現範囲を超えても標準偏差を求められる場合がある。
- `weighted_pvariance` は重み 0 の値を中心化や尺度の計算からも除く。

[行列の重み付き平均](../bioc/summaries.md)では、同じ行列を配列・遅延行列・圧縮列のどれで
読んでも同じ積和を使う。1 列に対する `weighted_mean` とは丸めの位置が異なるため、
結果の下位の桁が違う場合がある。

### 重み付き中央値と MAD

`weighted_median(w,x)` は重みが 0 の項を除き、値の昇順で累積重みを求める。
重みの区間の中心を通る折れ線を、総重量の半分で読む。
値が同じなら元の順を保つので、重みが異なるときは同値の並べ方も補間に影響する。
`weighted_median(interpolate=false,w,x)` は累積重みが半分を超える値を使い、
ちょうど半分なら両側の平均を取る。反復回数なら `frequency_median counts x` が
繰り返して並べた列と同じ中央値を、列を展開せずに返す。

```yulang
use std::stats::weights::*
use std::stats::methods::*

my x = [0.0,0.0,10.0]
my w = [2.0,1.0,5.0]
my n = [2,1,5]
say: x.weighted_median w
say: weighted_median(interpolate=false,w,x)
say: (x.frequency_median n,x.frequency_mad n)
```

```text
5.0
10.0
(10.0, 0.0)
```

`weighted_mad(w,x)` と `frequency_mad counts x` は、それぞれの中央値から測った
絶対偏差について、同じ計算方法でもう一度中央値を取る。`weighted_mad` も
`interpolate=false` を指定できる。ベクトルの `mad` と同様に倍率は掛けない。
行・列別の倍率と [MatrixGenerics との対応](../bioc/summaries.md)も参照。

### 同値の順序を R の matrixStats に合わせる

`weighted_median_r w x` と `weighted_mad_r w x` は R 4.5.3 と
[matrixStats 1.6.0 の補間](https://github.com/cran/matrixStats/blob/1.6.0/src/weightedMedian_lowlevel_template.h)
に合わせて、正の重みがある位置を並べ替える。Yulang だけで実行できる。
同じ値に異なる重みを付けると、補間に使う隣同士の重みが変わることがある。

```yulang
use std::stats::weights::*
use std::stats::methods::*

my x = [0.0,0.0,-35.0]
my y = [0.0,0.0,98.0]
my w = [1.0,3.0,4.0]
my v = [1.0,2.0,5.0]
say: (x.weighted_median w,weighted_median_r w x)
say: (y.weighted_mad v,y.weighted_mad_r v)
```

```text
(-7.0, -15.0)
(49.0, 48.0)
```

`x` では、`-35` の隣に来る 0 の重みが、入力順なら 1、R の順なら 3 になる。
`y` では最初の中央値はどちらも 56 だが、絶対偏差 `[56,56,42]` を改めて
並べる段階で差が出る。`weighted_mad_r` の倍率は 1 で、R の
`weightedMad(x, w, constant=1)` に対応する。

R の [quick ソート](https://stat.ethz.ch/R-manual/R-devel/library/base/html/sort.html)
は同値の順序を保証しない。`_r` は上記の版を対象に、正規化と補間の計算順も合わせる。
重みや値の桁が大きく異なるときは、整数で重みの区間を扱う既定の関数が適している。
計算の範囲と例外は[照合記録](../../notes/verification/2026-12-23-weighted-median.md)を参照。

### 補間せずに境界の選び方を指定する

`weighted_median_with rule w xs` は、累積重みが半分を超える最初の値を使う。
ちょうど半分で切れる場合は境界の両側が候補になる。下の例では 0 と 1 の重みの和も、
10 と 11 の重みの和も 3 なので、候補は 1 と 10。

```yulang
use std::stats::weights::*
use std::stats::methods::*

my xs = [0.0,1.0,10.0,11.0]
my w = [2.0,1.0,2.0,1.0]
say: weighted_median_with tie_min w xs
say: xs.weighted_median_with tie_max w
say: xs.weighted_median_with tie_mean w
say: xs.weighted_median_with tie_weighted w
```

```text
1.0
10.0
5.5
5.5
```

| [matrixStats の `ties`](https://github.com/cran/matrixStats/blob/1.6.0/R/weightedMedian.R) | 渡す関数 | 選び方 |
| --- | --- | --- |
| `min` | `tie_min` | 小さい方 |
| `max` | `tie_max` | 大きい方 |
| `mean` | `tie_mean` | 二つの算術平均 |
| `weighted` | `tie_weighted` | 境界の左右の合計重みで加重平均 |

自分で選ぶ場合は `median_cut` から `float` を返す関数を渡す。`lower` と `upper` が候補値、
`lower_weight` と `upper_weight` が左右の合計重みの比率である。候補が一つなら関数を呼ばない。
R 4.5.3 と matrixStats 1.6.0 に合わせ、重みを正規化してから加算し、直前の累積値を
1 から引いて境界を判定する。丸めにより二つの平均が異なることがある。
重みの総和が溢れる場合は整数単位で判定する。`tie_mean` は和が溢れる場合だけ各値を先に半分にする。
常に整数単位で判定して平均を取るには `weighted_median(interpolate=false,w,xs)` を使う。

### 複数列をまとめる

[表の度数をそのまま使う実行例](weights.yu)では、行を複製せずに集計する。
行列版は先頭の `std::stats::covariance::*` にあり、`CovarianceAnalysis` では行列を左に置く。

```yulang
use std::stats::covariance::*

my rows = [[1,9],[3,5],[5,1]]
my w = [1.0,2.0,1.0]
say: weighted_covariance_matrix w rows
say: weighted_empirical_covariance w rows
say: weighted_correlation_matrix w rows
say: frequency_covariance_matrix [1,2,1] rows
```

`weighted_covariance_matrix` は補正あり、`weighted_empirical_covariance` は分母 `W`、
`frequency_covariance_matrix` は反復後の標本共分散の行列を返す。
`weighted_correlation_matrix` は重み付きの相関行列を直接求める。
欠測を含む表では、`complete_rows_at` の `indices` を使って重みも同じ行にそろえる。
