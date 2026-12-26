# 樹形図とヒートマップ

行は地点、列は時間帯とする。似た地点と似た時間帯をそれぞれ近くに並べると、
どの時間帯に値の大きな地点が集まっているかが分かる。
[9 地点の図](../yumark_statistics/README.md#人通りが増えたのは何時か)と[原稿](../yumark_statistics/clustered_matrix.yu)も参照。

## 二つの軸に木を作る

`std::bioc::ensemble` の `ClusterEnsemble` には、測定行列を受け手にする 5 種類の操作がある。
`x.cluster_matrix ids fields` は、行にも列にもユークリッド距離で
[最長距離法](../stats/clustering.md)を使う。別の手法に替えるには
`cluster_matrix_by` に行用と列用の関数を渡す。ここでは行は DIANA、列は平均距離法とした。

```yulang
use std::stats::cluster::*
use std::bioc::ensemble::*
use std::bioc::delayed::*
use std::mark::clusters::*

my x = [[2.0,7,1],[7.0,1,8],[3.0,8,2],[8.0,2,9]]
my ids = ["A","B","C","D"]
my fields = ["M","N","E"]
my m = x.cluster_matrix_by diana hclust_average ids fields
say m
say (m.row_order,m.col_order)
say (m.row_ids,m.col_ids)
say m.values.realize
my fig = m.heatmap_values_at 8.0
say: fig.contents.len > 0
```

```text
clustered_matrix(4 x 3)
([0, 2, 1, 3], [1, 0, 2])
([A, C, B, D], [N, M, E])
[[7.0, 2.0, 1.0], [8.0, 3.0, 2.0], [1.0, 7.0, 8.0], [2.0, 8.0, 9.0]]
true
```

結果の `clustered_matrix` は、並べ替えた `row_ids`、`col_ids`、
[遅延行列](sources.md)の `values` を持つ。`row_order`、`col_order` は表示位置から元の位置に
戻るための 0 始まりの添字である。上の 2 行目、1 列目にある 8 は、元の行番号 2、列番号 1 にある。

`row_tree` と `col_tree` には元の添字で表した `cluster_tree` が `just` に入る。
長さが 1 の軸では関数を呼ばず、木は `nil` になる。各軸には空でない異なる ID が必要となる。
入力は行のリスト、配列、疎行列、遅延行列など、`numeric_view` を持つ測定表を使える。
木を作るときは各要素を 1 回だけ読み、有限値を検査して全体を配列にする。行と列の関数はいずれも、
分類対象が外側に並んだ二重配列を受け取って木を返す。距離表の大きさにも注意したい。

## 木を再利用する

同じ地点を別の日にも測ったら、前日の木で並べると行の順が変わらずに済む。
`x.order_by_trees r c ids fields` は両軸の木を、`order_rows_by_tree` と
`order_cols_by_tree` は片方だけの木を受け取る。木のない軸は元の並びを保つ。
木が参照する番号に合わせて、表と ID を元の順で渡す。木だけでは ID の入れ替わりを検出できない。

```yulang
use std::stats::cluster::*
use std::bioc::ensemble::*
use std::bioc::delayed::*
use std::mark::clusters::*

my ids = ["A","B","C","D"]
my r = diana [[2.0],[7.0],[3.0],[8.0]]
my $reads = 0
my read i j =
    &reads += 1
    1.0*(10*i+j)
my x = delayed 4 3 read
my m = x.order_rows_by_tree r ids ["M","N","E"]
say (m.row_ids,$reads)
say: m.values.matrix_region 1 1 2 1
say $reads
my fig = r.cut_dendrogram 2 ids
say: fig.contents.len > 0
```

```text
([A, C, B, D], 0)
[[21.0], [11.0]]
2
true
```

木を渡す場合は、並べ替えるだけなら測定値を読まない。
`matrix_region` で表示位置の行番号 1、2 と列番号 1 を選ぶと、その 2 マスだけを読み出す。

## 描き方を選ぶ

`std::mark::clusters` の `ClusterPictures` は [YuMark の図](../yumark_statistics/README.md)を返す。

| メソッド | 図に表示する内容 |
| --- | --- |
| `t.dendrogram` | 左に根、右に元の行番号を置く樹形図 |
| `t.named_dendrogram ids` | 行番号の代わりに元の順で与えた ID を表示 |
| `t.cut_dendrogram k ids` | `t.cut k` と同じ群番号を添え、各群の中の枝を着色 |
| `m.clustered_heatmap` | 両軸の ID、木があればその枝、値の絶対値の最大を両端とする色 |
| `m.clustered_heatmap_at limit` | 指定した正の有限値を使い、色の範囲を `−limit` から `limit` に固定 |
| `m.heatmap_values`、`m.heatmap_values_at limit` | それぞれの色に加え、測定値を有効数字 3 桁まで表示 |

図では負が橙、正が青緑で、ゼロ付近は淡くなる。すべて 0 の表には自動で 0 だけの凡例が付く。
範囲外の値は両端の色になり、数字には元の測定値を使う。行や列ごとの標準化は行わない。
ヒートマップは表示する全要素を読み出す。大きな表では先に表示範囲を絞る。
