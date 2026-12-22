# 統計図の計算値

## 階級、分布、参照線　`std::stats::plot_data`

[端末で数値を確認する例](plot_data.yu)。
`histogram_data edges xs` は階級境界、度数、中心、相対度数、密度を返す。
各階級は左端を含み、最終階級だけ右端も含む。`included` と `excluded` は
範囲内外の点数。`mass` と `density` は範囲内の点に対して正規化する。
幅が異なるときは、幅と `density` の積が `mass` に等しい。

```yulang
use std::stats::plot_data::*
use std::stats::methods::*

my x = [1,2,2,3,4,5,5,6,7,15]
say: x.histogram_data [0,2,4,8,16]
say: x.histogram_breaks
say: x.box_summary 1.5
say: x.ecdf_points
```

- `equal_breaks bins xs` は最小から最大までを等分する。全値が等しい場合は
  両側に 0.5 と絶対値の 5% の大きい方の余白を加える。
- `sturges_bins` は Sturges の階級数、`fd_width` は Freedman–Diaconis の幅。
  `histogram_breaks` は狭い方の幅を使って等分し、階級数の上限を標本数とする。
  四分位範囲が 0 なら Sturges、全値が等しい場合は 1 階級。
- `ecdf_points` の `x` は重複を除いた昇順の値、`before` と `after` は
  その値での経験分布関数の左極限と関数値。
- `box_summary multiplier xs` は線形補間で四分位数を求める。第 1・第 3
  四分位数から四分位範囲の指定倍だけ外側に境界を置き、ひげを境界内の観測まで延ばす。
  境界外の値は `outliers` に入力順で残す。

```yulang
use std::stats::plot_data::*
use std::stats::laws::*

my x = [1,2,2,3,4,5,5,6,7,15]
my h = bandwidth_nrd0 x
say: density_grid 6 h x
say: qq_line (normal 0 1) x
say: qq_band 0.95 (normal 0 1) 5
```

`grid_points n lo hi` は両端を含む n 点を返す。
`bandwidth_nrd0` は R の `bw.nrd0` に合わせたガウス核の帯域幅。
`density_grid n bandwidth xs` は両端を帯域幅の 3 倍ずつ広げて `kde` を評価する。
`qq_line law xs` は理論分位点を横軸、標本分位点を縦軸とし、両側の四分位点を通る直線を返す。
`qq_band level law n` は既知の連続分布から独立に n 回引いたときの
各順序統計量の等裾区間。ベータ分布の分位点を `law.ppf` で変換する。
帯全体の同時被覆や、同じ標本で母数を推定した場合の被覆には使えない。
`std::stats::methods` の `DistributionGraphics` でも呼び出せる。
