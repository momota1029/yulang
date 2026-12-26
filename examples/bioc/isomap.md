# 曲がった道を展開する

折れ曲がった道の両端は、直線では近く見える。
`std::bioc::isomap` は[近い地点](neighbors.md)を結び、その辺をたどった最短距離から
[主座標](../stats/ordination.md)を求める。行は地点、列は座標。

## どの辺をたどったか

次の 5 地点は 1 ずつ進む階段の形に並ぶ。半径 1 でつなぐと、道の両端は直線距離で
√8、道沿いに測れば 4 離れている。`Geodesics` の操作は
`neighbor_result` を受け取る。

```yulang
use std::bioc::neighbors::*
use std::bioc::isomap::*

my road = [[0.0,0.0],[0.0,1.0],[1.0,1.0],[1.0,2.0],[2.0,2.0]]
my graph = road.find_neighbors 1.0
say: graph.geodesic_path 0 4
say: graph.geodesic_distances_at [4,0]
say graph.geodesic_components.membership
my fit = graph.isomap_neighbors 2
say fit
```

```text
just {distance: 4.0, vertices: [0, 1, 2, 3, 4]}
[[4.0, 3.0, 2.0, 1.0, 0.0], [0.0, 1.0, 2.0, 3.0, 4.0]]
[0, 0, 0, 0, 0]
isomap_fit(points=5, landmarks=5, axes=1)
```

- 片方から近傍に入れば両方向に通れる。往復の長さが異なる場合は短いほうを使う。
  同じ位置の別の点を結ぶ長さ 0 の辺も残す。自己辺や同じ行に同じ相手を重ねた表は受け付けない。
- `geodesic_components` の `membership` は成分の番号、`sizes` は成分ごとの点数。
  `geodesic_path` は始点と終点を含む最短経路を一つ返す。到達できなければ `nil`。
- `geodesic_distances_at` は指定行から全点への距離、`geodesic_distances` は全点間の対称行列。
  後者は加算順による丸めの差を避けるため上三角を下三角に写す。
  全点に到達できないとき、距離表の計算と Isomap は中止する。
  成分を調べてから近傍の大きさを見直すか、成分ごとに解析する。

## 行から地図を作る

`Isomap` の `isomap k axes x` は `x.find_knn k` を `isomap_neighbors axes` に渡す。
索引が手元にあれば `x` の位置に置ける。距離表や独自の距離を使うときは
`isomap_distances k axes space` に `precomputed` や `with_metric` の結果を渡す。
k は自分を除いた個数、`axes` は残す軸数の上限。実際には正の固有値に対応する軸だけを残す。

```yulang
use std::bioc::isomap::*
use std::stats::distance::*

my line = [[0.0],[0.0],[1.0],[3.0],[6.0]]
my full = line.isomap 3 2
say full
my fit = (with_metric manhattan line).isomap_distances 3 2
say fit.geodesics[0]
say fit.axes.dimensions
```

```text
isomap_fit(points=5, landmarks=5, axes=1)
[0.0, 0.0, 1.0, 3.0, 6.0]
1
```

## 代表点を選んでから新しい点を置く

全点からの探索と固有値分解が重いときは、m 個の代表点に絞る。
`landmark_isomap k ids axes x` は代表点の行番号を順に指定する。
`farthest_isomap k start count axes x` は `start` から始め、
その時点で最寄りの代表点まで最も遠い点を一つずつ選ぶ。
近傍表があれば `landmark_isomap_neighbors ids axes graph`、
`farthest_isomap_neighbors start count axes graph` で同じ操作ができる。

```yulang
use std::bioc::neighbors::*
use std::bioc::isomap::*
use std::stats::distance::*

my x = [[0.0],[0.0],[1.0],[3.0],[6.0]]
my ref = x.kd_index
my fit = ref.farthest_isomap 3 0 3 2
say fit.cover.landmarks
say fit.cover.radii
my extra = [[2.0],[4.0]]
my links = ref.query_knn 2 extra
say: fit.isomap_distances_to links
my placed = fit.project_isomap_neighbors links
say: euclidean placed[0] placed[1]
say: fit.project_isomap 2 extra ref == placed
```

```text
[0, 4, 3]
[6.0, 3.0, 1.0]
[[2.0, 4.0, 1.0], [4.0, 2.0, 1.0]]
2.0
true
```

`isomap_fit.coordinates` は元の行順を保つ。`cover.landmarks` は選んだ順、
`cover.radii` は点を加えるごとに記録した最大の残り距離。`geodesics` は代表点から全点への m 行の距離表。
`axes` のスペクトルやストレスは代表点についての値である。
全体で近傍が保たれたかどうかは[近傍の診断](manifold.md)で別に確かめられる。

`isomap_distances_to` は追加点から各代表点へ、元の表の近傍を一つ経由する最短距離を返す。
`project_isomap_neighbors` はその距離から新しい座標を求める。`project_isomap` は近傍検索もまとめて行う。
元と同じ行順・同じ尺度の参照表または索引を渡す。追加点を経由した近道は作らない。

点数 n、近傍表の要素数 e とすると、グラフを作った後は m 回の Dijkstra 法に
O(m(n+e) log n) 時間、距離とグラフに O(mn + e) 領域を使う。
代表点間の主座標分析と残りの点の投影が別に必要になる。全点版は m = n。
全点が同じ場所で正の軸を作れない場合は中止する。

比較の対象は [vegan の isomap](https://rdrr.io/cran/vegan/man/isomap.html) と
[scikit-learn の Isomap](https://scikit-learn.org/stable/modules/generated/sklearn.manifold.Isomap.html)。
同距離の境界、分断時の扱い、軸の符号には実装差がある。
