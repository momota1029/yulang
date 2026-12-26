# 近くを歩いてたどり着く頂点から群を分ける

[近傍グラフ](neighbors.md#近傍をグラフにする)の辺に沿って数歩進むとする。
二つの点から出発して同じ頂点に着きやすければ、それらを同じ群にする候補とみなす。
`std::bioc::walktrap` では、出発点ごとに到達確率を計算し、隣り合う群を順にまとめる。
確率は行列から直接求めるので乱数の種は要らない。

## 座標表から分ける

`GraphWalks` の `knn_clusters` は各行を近い `k` 行と結び、`snn_clusters` は共通の近傍の順位から
重みを付けて、どちらも 4 歩の Walktrap を行う。`snn_clusters_by` では共通の近傍の
件数や Jaccard 係数を重みにできる。測定値の表や近傍索引を渡せる。

```yulang
use std::bioc::graphs::*
use std::bioc::walktrap::*

my x = [[0.0],[0.4],[1.0],[4.0],[5.2],[5.3]]
say (x.knn_clusters 2).membership
say (x.snn_clusters 2).membership
say (x.snn_clusters_by snn_jaccard 2).membership
```

```text
[0, 0, 0, 1, 1, 1]
[0, 0, 0, 1, 1, 1]
[0, 0, 0, 1, 1, 1]
```

## 同じグラフをいくつの群に分けるか

二つの三角形を 1 辺でつなぎ、孤立点を加えたグラフを使う。
`walktrap` は 4 歩、解像度 1 で、[モジュラリティ](clusters.md#解像度を選ぶ)が最大となる段階を選ぶ。
`walktrap_steps steps` で歩数、`walktrap_at resolution steps` で解像度と歩数を指定できる。

```yulang
use std::bioc::graphs::*
use std::bioc::sparse::*
use std::bioc::walktrap::*

my g = knn_graph [[1,2],[0,2],[0,1,3],[4,5],[3,5],[3,4],[]]
my f = g.walktrap
say (f.membership,f.sizes,f.merges)
my t = f.tree
say: t.walktrap_cut 2
say: t.walktrap_cut 6
say (t.best_walktrap 9.0).sizes
my sizes = (g.walktrap_sweep 4 [0.0,1.0,9.0]).map: \d -> d.sizes
say sizes
```

```text
([0, 0, 0, 1, 1, 1, 2], [3, 3, 1], 4)
[0, 0, 0, 0, 0, 0, 1]
[0, 0, 1, 2, 3, 4, 5]
[1, 1, 1, 1, 1, 1, 1]
[[6, 1], [3, 3, 1], [1, 1, 1, 1, 1, 1, 1]]
```

`walktrap_result` は入力順の所属 `membership`、群ごとの頂点数 `sizes`、選んだ段階までの
結合回数 `merges` と得点 `score`、全段階の得点 `scores` と解像度 `resolution` を持つ。
得点が同じなら初めの段階を選ぶ。

- `g.walktrap_merges steps` と `f.tree` は、各成分の結合を記録した `walktrap_tree`。
  `size` は頂点数であり、`left[i]` と `right[i]` が結合して `size + i` 番の節点になる。
  番号はすべて 0 始まり。`costs[i]` は結合によって増える群内の重み付き平方和を示す。
- `t.walktrap_cut k` は `k` 群で止めて所属を返す。孤立点は一つの群を保つ。
  例のグラフで選べる群数は 2 から 7 まで。
- `t.best_walktrap r` は結合の順を保ったまま解像度を変えて得点を計算し直す。
  `g.walktrap_sweep steps resolutions` も一つの結合履歴を共有する。各段階の得点は
  `internal[i] − r × expected[i]`。`internal` は群内の辺の重みの割合、`expected` は
  群ごとの重み付き次数の割合を二乗した和である。0 番は結合前の値。

## 出発点と歩数を選んで確率を調べる

`walk_probabilities` は指定順に出発点を行、到着点を列とする
[疎行列](sparse.md)を返す。次は 3 点を直線につなぎ、4 点目を孤立させたグラフ。
1 歩目では頂点 0 から 1 に進む確率と、その場にとどまる確率が等しい。

```yulang
use std::bioc::graphs::*
use std::bioc::sparse::*
use std::bioc::walktrap::*
my g = knn_graph [[1],[2],[],[]]
say (g.walk_probabilities 1 [0,3,0]).realize
```

```text
[[0.5, 0.5, 0.0, 0.0], [0.0, 0.0, 0.0, 1.0], [0.5, 0.5, 0.0, 0.0]]
```

- 入力は両方向で重みが一致する非負の正方行列。確率を調べるときは 0 歩以上、分割には 1 歩以上を指定する。
  各頂点に接する辺の重みの平均に相当する自己ループを、歩くときだけ加える。
  もとの対角要素は自己ループの両端分の重みとして次数の和に 1 回、辺の端の数に 2 回入れる。
  孤立点から出発した場合はその地点にとどまる。
- 群の到達確率を所属する頂点の平均で表す。二つの群の差の二乗を到着点の重み付き次数で割り、
  頂点について足した値に、両群の大きさの積を和で割って掛ける。重み付き次数は自己ループを
  加えた後の値を使い、正の最小値が 1 になるようにそろえる。隣接する群のうち増加分が最小の組を選び、
  完全な同点ではそれぞれの群の先頭頂点を小さい順に比べる。
- 到達した頂点だけを記録する。混み合ったグラフや長い歩数では必要な要素数が頂点数の二乗に近づく。
  [原論文](https://arxiv.org/abs/physics/0512106)と
  [igraph](https://r.igraph.org/reference/cluster_walktrap.html)の
  [比較記録](../../notes/verification/2026-12-27-bioc-clusters.md#短いランダムウォーク)を参照。
