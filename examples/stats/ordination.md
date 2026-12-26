# 距離から点の配置を求める

[距離の指定](clustering.md) ・ [数値とカテゴリの混合表](gower.md) ・ [固有値分解](spectral.md) ・ [統計ガイド](README.md)

主座標分析（PCoA、古典的多次元尺度構成法）は、点どうしの距離に合う位置を求める。
測定値の行列がなくても、距離の表や `Dissimilarity` を満たす値から始められる。

## 長方形の四隅を比べる　`std::stats::ordination`

```yulang
use std::stats::distance::*
use std::stats::ordination::*

my x = [[0.0,0.0],[3.0,0.0],[3.0,4.0],[0.0,4.0]]
my direct = pcoa_rows 2 x
my routes = with_metric manhattan x
my fit = pcoa 2 routes
say direct.eigenvalues
say fit.eigenvalues
say fit.goodness
say fit.positive_goodness
say fit.stress
my adjusted = pcoa_lingoes 2 routes
say adjusted.correction
say adjusted.stress
say adjusted.corrected_stress
```

`pcoa_rows k rows` は各行を 1 点とし、直線距離を使う。
3 × 4 の長方形の四隅では、正の固有値が 16 と 9 の二つになり、2 軸で距離を再現できる。

`pcoa k space` に縦横の移動距離を渡すと、固有値は 28、21、0、−12 になる。
長方形の対角を移動する距離が 5 から 7 に変わったため、直線距離ではすべての組を
同時に再現できない。結果の `pcoa_fit` には次の量がある。

| フィールド | 読み方 |
| --- | --- |
| `eigenvalues`、`positive`、`negative` | 固有値の降順と、正・負の軸の本数 |
| `coordinates`、`dimensions` | 1 点 1 行の座標。指定した上限 k と正の軸数の小さいほうが列数 |
| `negative_coordinates` | 負の固有値に対応する座標。正の全軸の距離の二乗から、この座標の距離の二乗を引くと元の二乗距離に戻る |
| `shares`、`positive_goodness` | 各表示軸の固有値を正の固有値の合計で割った値と、その表示分の和。この例の和は 1 |
| `goodness` | 表示した固有値の和を全固有値の絶対値の和で割った値。この例では 49/61 |
| `stress` | 表示した座標での距離と入力距離の差の二乗和を、入力距離の二乗和で割って平方根を取った値。全組を等しく数える |
| `correction`、`corrected_stress` | Lingoes の補正定数と、補正後の距離に対する同じ誤差 |

`pcoa_lingoes k space` は補正前の重みなしの最小固有値が負のとき、その絶対値 c を使い、
異なる点の距離 d を √(d² + 2c) に変える。例では c は 12 で、2 軸で補正後の距離に
ほぼ一致する。同じ配置で入力距離と比べた `stress` は約 0.455 になる。
この補正を使ったとき、正の全軸と負の軸から復元されるのは補正後の二乗距離である。

## 重みを指定し、あとから点を加える

```yulang
use std::stats::methods::*
use std::stats::distance::*
use std::stats::ordination::*

my rows = [[0.0],[2.0],[4.0]]
my d = rows.with_metric euclidean
my f = d.weighted_pcoa [1.0,2.0,1.0] 2
say f.dimensions
say f.coordinates
say f.pcoa_distances
say: f.pcoa_residuals d
my extra = f.project_pcoa [[2.0,0.0,2.0],[5.0,3.0,1.0]]
say extra
say: euclidean extra[0] extra[1]
```

`weighted_pcoa weights k space` は有限な正の重みを使って中心と軸を求める。
全員の重みを一律に 3 倍すると固有値は 3 倍になるが、点どうしの距離は変わらない。
`weighted_pcoa_lingoes` は同じ引数で距離の補正を行ってから重みを適用する。

`project_pcoa distances fit` は新しい点ごとに、既存の全点までの距離を元の行順で受け取る。
軸を固定したまま座標を返す。この例では新しい 2 点の投影距離が 3 になる。
補正を使った場合も新しい点への距離は元の尺度で入れる。新しい点は既存のどの点とも
別の点として扱うので、すべての二乗距離に加えた共通の定数は中心化で消える。
遠い点のほぼ等しい距離を扱うため、入力した距離の最小値を a として、
各距離 d との差を (d − a)(d + a) の形で計算する。入力の時点ですでに
同じ値に丸められた二つの距離を区別することはできない。

`pcoa_distances fit` は表示座標間の直線距離を行列にし、`pcoa_residuals space fit` は
入力距離から表示距離を引いた値を上三角の行順に返す。別の距離表と比較するときは
点の順をそろえる。

`fit.pcoa_discrepancies space` は点の組を差の絶対値の降順に返す。
同点では上三角の行順を保つ。各 `pcoa_pair` に行位置 `first` と `second`、
元の距離 `original`、座標で測った距離 `displayed`、その差 `residual` が入る。
[12 館の例](../yumark_statistics/README.md#図で近い二館は本当に似ているか)では、
`std::mark::clusters` の `pcoa_plot_at` で選択した館に名前を添え、
`pcoa_shepard` でずれの大きい組を調べる。

## 計算の範囲

- 2 点以上、軸数の上限は 1 から点数 − 1 まで。全距離が 0 のときや、必要な距離が欠損なら中止する。
  各点対を一度読み取り、二乗する前に最大距離で割る。`scale` はその最大距離、
  `row_means` と `grand_mean` は補正を含む内部尺度での二乗距離の平均、
  `weights` は合計を 1 にした重み、`projection` は新しい点の投影に使う。
- 符号の判定では最大絶対固有値の 16 × 点数 × 2⁻⁵² 倍以下を 0 とする。
  軸の向きや、重根に対応する軸の選び方は実装により異なる。元の単位へ戻した
  非零固有値が浮動小数点数で表現できないときは中止する。入力の単位を換えてから再計算する。
- 距離の保持に点数の二乗、固有値分解の 1 周に点数の三乗に比例する処理が必要になる。
  全点を一度に扱えないときは、選択した行で軸を学習し、残りを投影できる。

R の [cmdscale](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/cmdscale.html)
と [wcmdscale](https://vegandevs.github.io/vegan/reference/wcmdscale.html) に対する
[照合方法](../../notes/verification/2026-12-27-bioc-clusters.md)も参照。
