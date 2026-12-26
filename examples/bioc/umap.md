# UMAP の近さを調べて配置する

`std::bioc::umap` は点ごとに距離の尺度を調整し、近所の関係を重み付きの
[疎行列](sparse.md)にまとめる。そのグラフを使って点を配置する。
入力の 1 行は 1 点。グラフを作り直さずに初期位置や更新幅を替えられる。

## 小さな地図を作り、あとで 2 点を加える

`UMAP` の `umap seed k dimensions epochs x` は乱数の種、近傍の大きさ、表示する次元、
反復回数、座標表を受け取る。たとえば `x.umap 37 4 2 60` で乱数から始められる。
例では同じ表で索引を共有し、グラフの固有ベクトルから始める。

```yulang
use std::bioc::umap::*
use std::bioc::neighbors::*
use std::bioc::sparse::*
use std::bioc::manifold::*
my x = [[1,0],[2,0.25],[3,-2],[4,3],[5,2],[6,1],[7,0.5],[8,0]]
my ref = x.kd_index
my graph = ref.umap_graph 4
my axes = graph.umap_spectral 2
my plan = umap_options(learning_rate=0.25,negative_sample_rate=3,0.1)
my fit = graph.umap_from plan 37 60 axes.coordinates
say graph
say graph.graph.nnzero
say fit
say (x.embedding_quality 2 fit.coordinates).shared
my queries = [[1.5,1.0],[4.0,1.0]]
my links = ref.query_knn 4 queries
my center = fit.umap_barycenters links
my placed = fit.project_umap 73 12 queries ref
say: center == (fit.project_umap_neighbors 73 0 links).coordinates
say: placed.coordinates == (fit.project_umap_neighbors 73 12 links).coordinates
```

```text
umap_network(points=8, neighbors=4)
26
umap_fit(points=8, axes=2, epochs=60)
[2, 2, 2, 2, 2, 1, 2, 2]
true
true
```

[近傍の診断](manifold.md)を見ると、5 番の地点では近い 2 点のうち 1 点が入れ替わった。
図の点間距離や群の間隔を元の距離と同じ単位で解釈することはできない。

`umap_fit.coordinates` は元の行順を保つ。`project_umap` は同じ行順・尺度の参照表か
索引を使い、新しい点から元の点を k 個ずつ探す。`project_umap_neighbors` は
`query_knn` 済みの表から始める。戻り値 `umap_projection` の `coordinates` は
問い合わせ順。初期値は `umap_barycenters` の重み付き平均。0 回ならそのまま、
1 回以上なら元の地図を固定して追加点だけを動かす。別の追加点を近傍には使わない。
乱数の消費順に依存するため、問い合わせの順序やバッチを替えると結果は変わり得る。

## 近傍の大きさと辺の重み

`umap_graph` などに渡す k は **自分を含めた数**。2 から行数までを指定する。
[近傍表](neighbors.md)で渡すときは **自分を除く k−1 点** を距離の昇順に並べる。

| 入口 | 距離を与える方法 |
| --- | --- |
| `umap_graph k x`、`umap_graph_by connectivity mix k x` | 行列、遅延行列、疎行列、または近傍索引 |
| `umap_graph_neighbors t`、`umap_graph_neighbors_by connectivity mix t` | `find_knn` の結果と同じ形式の `neighbor_result` |
| `umap_graph_distances k d`、`umap_distances seed k dimensions epochs d` | `with_metric`、`precomputed` などの距離の読み手 |

`umap_network.links` は対称化前の `umap_links`。`index` は近い順の行番号、
`rho` は重みが 1 になる半径、`sigma` はそれより遠い点の減衰幅である。
`connectivity`（既定 1）は正の距離だけを数えた順位で、端数は隣同士で補間する。
半径内では 1、外では exp(−(距離−半径)/幅) を `weights` に入れる。
重みの合計 `mass` が log₂(k) になるように幅を選ぶ。
同距離の点や幅の下限のために目標より大きくなることがある。
近傍が 1 点だけの k = 2 では重みを 1 とする。

`umap_query_links` は新しい点の近傍に同じ処理を行う。半径に使う順位を 1 だけ下げて
0 以上に保ち、幅の計算では最も近い点を一つ除く。座標の重み付き平均には k 点とも使う。

向きごとの重みを a、b とすると、`mix`（既定 1）で
積 ab と和集合 a+b−ab の間を補間する。`umap_network.graph` はその対称行列。
次の表で 4 番から 3 番へは近傍に入り、逆向きは入らない。積を使うと 4 番が孤立する。

```yulang
use std::bioc::umap::*
use std::bioc::sparse::*
use std::bioc::communities::*

my x = [[0.0],[1.0],[3.0],[4.0],[8.0]]
my a = x.umap_graph 2
my b = x.umap_graph_by 1 0 2
my c = x.umap_graph_by 1 0.5 2
say a.links.index
say a.graph.weak_components.sizes
say b.graph.weak_components.sizes
say: c.graph.sparse_value 3 4
```

```text
[[1], [0], [3], [2], [3]]
[2, 3]
[2, 2, 1]
0.5
```

## 初期位置と更新幅

- `fit_umap seed dimensions epochs graph` は各座標を −10 から 10 の一様乱数で初期化する。
  `umap_seeded plan seed dimensions epochs graph` は更新計画も指定できる。
  `umap_from plan seed epochs initial graph` は任意の初期座標を取る。
- `umap_spectral dimensions graph` は正規化ラプラシアンの最小の非自明な軸を使う。
  グラフが一つにつながっていることが条件。`umap_axes` の `values` は固有値、
  `residuals` は単位固有ベクトルごとの残差のノルム。座標は最大絶対値を 10 にそろえる。
- `umap_spectral_approx seed iterations dimensions graph` は
  [乱択 SVD](randomized.md) を使う。近似の反復を増やす際は残差も見る。
  必要な軸と余分な 5 軸で行数に達する場合は通常の SVD で求める。
- `umap_options` は位置引数 `min_dist` に 0 から `spread` までを受け取り、`umap_plan` を返す。
  既定の計画は `min_dist` が 0.1、`spread` が 1、初期学習率 `learning_rate` が 1、
  負例の比率 `negative_sample_rate` が 5、反発の強さ `repulsion` が 1。
  `fit_umap_curve min_dist spread` は 300 点で曲線を当てはめる。
  `umap_curve` の `a` と `b` は正の係数。`umap_similarity` は距離 r に
  1/(1+a r²ᵇ) を返す。`min_dist` は点間距離の厳密な下限を保証しない。

疎行列の列順に辺を走査する。t 回目までに、最大重みに対する辺の比率に t を掛けて
切り捨てた回数だけ正例を更新する。正例の時点で、その比率と負例の比率から決まる
累計数まで参照点を抽出する。`updates` は正例の更新数、`draws` は自分を引いた場合も含む
抽出数、`seed` は終了時の乱数状態。`std::stats::sample` と同じ 1 から 2147483646 の種を使う。
学習率は線形に減らす。正例は両端を、負例は始点だけを動かす。初期位置は点ごとに分けておく。

近傍検索後のグラフの保存は O(nk)。通常の学習では全点間の距離行列を作らない。
`umap_spectral` は全行列を分解するため O(n²) の領域が必要になる。
[uwot の UMAP](https://jlmelville.github.io/uwot/reference/umap.html) と
[追加点の投影](https://jlmelville.github.io/uwot/reference/umap_transform.html) を参照。
グラフ、曲線、投影の初期値を比較対象とする。乱数、更新順、初期化の既定値には実装差がある。
