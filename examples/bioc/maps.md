# 同じ行を二つの地図で見比べる

`std::mark::manifold` の `ManifoldPictures` は、2 列の座標表や
[近傍の保存を調べた結果](manifold.md) から YuMark の図を作る。
行の順序をそろえてから渡す。左右で横と縦の比率を保ち、各図を個別に拡大する。
長さの絶対値を左右で直接比べることはできない。

```yulang
use std::bioc::manifold::*
use std::mark::manifold::*
my x = [[0.0,0],[1.0,0],[2.0,0.5],[4.0,1],[9.0,1],[10.0,1.5],[11.0,2]]
my y = [[0.0,0],[1.0,0],[10.0,1.5],[4.0,1],[2.0,0.5],[9.0,1],[11.0,2]]
my labels = ["A","A","B","A","C","B","C"]
my ids = ["a","b","c","d","e","f","g"]
my pairs = [(0,1),(1,2),(3,4)]
my delta = x.neighborhood_changes 2 0 y
my scores = x.embedding_sweep [2,1,3] y
my strict = x.embedding_sweep [3,1,2] x
my layout = x.map_tracks "Original" "Map" labels pairs y
my local = x.neighborhood_map_at ids "Original" "Map" delta y
my changes = delta.rank_plot_at ids
my trace = scores.preservation_plot
my comparison = scores.retention_comparison "Map" "Original" strict
say [layout.width,local.width,changes.width,trace.width,comparison.width]
say: (x.map_tracks "Original" "Map" labels [] y).contents == (x.map_comparison "Original" "Map" labels y).contents
say (delta.rank_plot.height == changes.height)
say: (x.neighborhood_map "Original" "Map" delta y).height == local.height
```

```text
[38000.0, 38000.0, 38000.0, 38000.0, 38000.0]
true
true
true
```

## 点の対応と線を決める

- `x.map_comparison left right labels y` は二つの図で同じ行に同じ色と形を使う。
  文字列 `left` と `right` は紙面に載る題名で、`labels` は各点の群名。
  群は最初に現れる順に並び、7 群目からは記号に番号を使う。
- `x.map_tracks left right labels edges y` は行番号の組で指定した線を両方の図に引く。
  線は点の背後に描く。線を引く指定と、座標を計算したときの近傍は別々に選べる。
  [丸めた紙を広げる例](../yumark_statistics/isomap.yu)では元の列に沿って点を結んだ。

## 一つの近所を追う

[橋を渡る距離の例](../yumark_statistics/neighborhoods.yu)では
`neighborhood_changes` で得た `neighborhood_delta` を使う。
図を描くときに距離を計算し直すことはない。座標を 2 列に絞っても、
元の多次元の距離で選んだ近所をそのまま示せる。

- `neighborhood_map` は注目した点を二重丸にする。左右に共通する近所は丸、
  離れた点は四角、新たに入った点は三角で描く。線はその図での近所を表す。
  `neighborhood_map_at` に全行の一意な名前を渡すと、近所の点に引出線と名前を添える。
- `rank_plot` と `rank_plot_at` は近所の和集合を各点 1 行で描く。白丸が元の順位、
  塗り丸が地図での順位で、背景に色の付いた範囲が上位 k 点を表す。
  同順位なら二つの丸が重なる。`_at` には地図と同じ名前の一覧を渡す。
  大きな k では図が縦長になり、引出線も混み合う。

## 近所を広げて比べる

- `preservation_plot` は `embedding_sweep` などで得た報告を k の昇順に並べ、
  一致率、信頼度（trustworthiness）、連続性（continuity）を百分率で描く。
- `retention_comparison` は二つの配置の一致率と、無作為に k 点を選んだ場合の
  期待値 k/(n−1) を並べる。[駅の例](../yumark_statistics/embeddings.yu)では
  t-SNE と UMAP のどちらも、元の 6 列を基準に一致率を求めた。

同じ母集団の同じ行を、重複も含めて同じ順で調べた結果を渡す。
比較する二つの報告には同じ k が必要。k の順序は自由で、
同じ k と同じ指標値が繰り返された場合は一度だけ描く。

## 向きと大きさを合わせて一枚に重ねる

[位置合わせ](procrustes.md)をした後の `procrustes_plot` は基準の点を白丸、
変換した点を塗り丸で描く。`procrustes_plot_at` には全点の一意な名前を渡す。
指定する 2 軸の番号は 0 始まり。右表には全軸で測ったずれの大きい順に
最大 5 点を示し、重みが 0 の行には `Fit` の列に `No` と記す。
3 軸以上の表では、図で重なる点にも表示していない軸のずれが残り得る。

```yulang
use std::bioc::procrustes::*
use std::mark::manifold::*
my x = [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[2.0,2]]
my target = [[10.0,18],[10.0,20],[12.0,18],[12.0,20],[19.0,22]]
my fit = x.procrustes_at [0,1,2,3] target
my names = ["A","B","C","D","E"]
my a = fit.procrustes_plot 0 1
my b = fit.procrustes_plot_at names 0 1
say: not (a.contents == b.contents)
say: [a.height,b.width]
```

```text
true
[16480.0, 38000.0]
```
