# t-SNE で近所を描く

`std::bioc::tsne` は 1 行を 1 点として、近い点を選ぶ確率を元の表と地図で近づける。
`TSNE` の `tsne seed target dimensions steps x` に乱数の種、パープレキシティ、
地図の次元、反復回数、座標表を渡す。`x.tsne seed target dimensions steps` とも書ける。
入力を標準化する場合や PCA を使う場合は、先に処理した座標を渡す。

## 途中で結果を見て、同じ計算を続ける

例では、8 地点で数えた 3 種類の来訪者数から配置を求める。
元の表から近さの確率を一度計算しておくと、初期値や更新幅を替えて利用できる。

```yulang
use std::bioc::tsne::*
use std::bioc::manifold::*
my x = [[1,0,0],[2,0,1],[1,1,1],[2,1,0],[8,4,6],[9,5,7],[8,5,7],[9,4,6]]
my p = x.tsne_probabilities 2.5
my plan = tsne_options(learning_rate=4.0,exaggeration=3.0,15)
my early = p.tsne_seeded plan 27 2 20
my fit = early.resume_tsne 80
say fit
say: fit.cost < early.cost
say: fit.coordinates == (p.tsne_seeded plan 27 2 100).coordinates
say (x.embedding_quality 3 fit.coordinates).shared
```

```text
tsne_fit(points=8, axes=2, iterations=100)
true
true
[3, 3, 3, 3, 3, 3, 3, 3]
```

`tsne_fit.coordinates` は地図の座標。例ではどの地点でも元の近所 3 点が地図の上位 3 点に残った。
離れた群どうしの間隔や群の広がりを元の距離と同じ尺度で読めるとは限らない。
[近傍の保存](manifold.md)を複数の k で比べたり、種やパープレキシティを替えたりして確かめる。

`resume_tsne` の引数は追加回数。`iterations` は累計、`cost` は通常の KL ダイバージェンス、
`contributions` はその行別の内訳。内訳は負にもなる。`seed` は初期値を生成した直後の乱数状態で、
初期座標を渡した場合は `nil`。再開には元の確率、更新計画、位置、速度、座標ごとの更新倍率を使う。
座標だけを初期値にして学習し直す場合とは区別する。

## 近い点を選ぶ確率

`perplexity_weights target ds` は、自分を除いた距離の列から正規分布の重みを求める。
目標は 1 から候補の数まで。同じ最短距離の候補を区別できない場合は、
その全員に同じ確率を置き、実際のパープレキシティを `effective` に返す。
`bandwidth` はその極限で `just 0.0`、全候補を等確率にする上端では `nil`。

```yulang
use std::bioc::tsne::*

my a = [0.0,0.0,2.0].perplexity_weights 1
say a.weights
say a.effective
say a.bandwidth
say (perplexity_weights 4 [1,2,3,4]).weights
```

```text
[0.5, 0.5, 0.0]
2.0
just 0.0
[0.25, 0.25, 0.25, 0.25]
```

`tsne_probabilities` は行間のユークリッド距離を使う。任意の[距離の読み手](../stats/clustering.md#自作の距離を渡す)
には `tsne_probabilities_distances` を使う。どちらも距離の二乗は関数の中で取る。
`tsne_affinities` の `bandwidths` と `effective` は行順。条件付き確率を対称化し、
両向きで合計が 1 になるようにした同時確率を `joint` に上三角の行順で保存する。
`tsne_matrix` は対角が 0 の対称行列に戻す。

## 初期座標と勾配を調べる

`tsne_from` は指定した地図から始める。`student_probabilities` は地図での同時確率、
`tsne_objective` は地図の KL ダイバージェンスと勾配を返す。

```yulang
use std::bioc::tsne::*
use std::stats::distance::*

my d = with_metric manhattan [[0],[1],[2],[3],[4]]
my p = d.tsne_probabilities_distances 2.5
my y = [[0.0,0.0],[0.0,0.2],[0.2,-0.1],[-0.5,-0.4],[1.0,0.1]]
my init = p.tsne_objective y
my plan = tsne_options(learning_rate=0.5,exaggeration=2.0,3)
my fit = p.tsne_from plan 9 y
say [p.tsne_matrix[0][0],y.student_probabilities[0][0]]
say: init.gradient[0][1] < 0.0
say: fit.cost < init.cost
say fit.seed
```

```text
[0.0, 0.0]
true
true
nil
```

`tsne_options` の位置引数は初期期間の長さ。返り値の `tsne_plan` には `learning_rate`（既定 50）、
`exaggeration`（12）、`momentum`（0.5）、`final_momentum`（0.8）を指定できる。
初期期間だけ引力を強め、その後に慣性を切り替える。更新ごとに全体の中心を原点に戻す。
`tsne_seeded` の初期値は標準偏差 0.0001 の正規乱数。種は 1 から 2147483646 まで。

`fit_tsne seed dimensions steps p` は初期期間を反復回数の 4 分の 1（切り捨て、上限 250）、
学習率を 50 と点数/48 の大きいほうにする。`tsne` と `tsne_distances` は
確率の計算と `fit_tsne` を一緒に行う。追加回数で初期期間は変化しない。

[原論文](https://www.jmlr.org/papers/v9/vandermaaten08a.html)に沿って、低次元側では
自由度 1 の Student 分布を使い、全点対で勾配を計算する。点数 n、地図の次元 d に対して
各反復は O(n²d) 時間、保存領域は O(n² + nd)。[Rtsne](https://rdrr.io/cran/Rtsne/man/Rtsne.html) の
`theta=0` との照合では同じ初期座標を使い、[更新式の係数](https://github.com/jkrijthe/Rtsne/blob/master/src/tsne.cpp)
に合わせて R 側の `eta` を `learning_rate` の 4 倍にする。最終配置は初期値や丸めにも依存する。
