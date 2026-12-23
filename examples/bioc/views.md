# 複数の測定と注釈を一緒に選ぶ

[実行例](views.yu)は同じ測定項目、同じ地点の 2 枚の行列をまとめて選ぶ。
[SummarizedExperiment](https://bioconductor.org/packages/release/bioc/html/SummarizedExperiment.html)
の行と列の対応を保ちながら、各行列には別々の読み出し元を使える。
この例では 1 枚目が[疎行列](sparse.md)、2 枚目がその値を読み出すときに 2 倍する[遅延行列](sources.md)になる。

```yulang
use std::bioc::*
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::views::*
use std::bioc::pcatools::*

my features = [["code","unit"],["u","m"],["v","s"]]
my sites = [["site","group"],["N","a"],["S","a"],["E","b"],["W","b"]]
my first = sparsify [[-1.0,1.0,0.0,0.0],[0.0,0.0,-2.0,2.0]]
my second = first.delayed_map (\x -> 2.0*x)
my all_sites = (source_experiment features sites first).add_source second
my sub = all_sites.subset_experiment [1,0] [3,0]
say sub.col_data
say: (sub.delayed_assay 1).row_means
say: sub.assay_at 0
my p = assay_pca(rank=just 1,1,all_sites)
say p.variance
say: p.project_assay 1 sub
```

```text
[[site, group], [W, b], [N, a]]
[2.0, -1.0]
[[2.0, 0.0], [0.0, -1.0]]
[80.0]
[[4.0], [0.0]]
```

## 必要なデータを決める

`std::bioc::views` の `source_experiment row_data col_data source` は
`experiment_view` を返す。各注釈表は先頭行が見出し、先頭列が一意な ID。
どの行列も特徴量を行、サンプルを列に置き、同じ順で渡す。

| 操作 | 読み出しの範囲 |
| --- | --- |
| `v.row_ids`、`v.col_ids`、`v.experiment_size` | 注釈と測定行列の個数を参照する |
| `add_source source v`、`with_source_at k source v` | 追加・置換時には形を調べる |
| `select_sources ids v` または `v.select_assays ids` | 測定番号の順だけを決める。同じ測定を複数回選べる |
| `subset_view rows cols v` または `v.subset_experiment rows cols` | 注釈と読み出し位置を同時に選ぶ |
| `v.delayed_assay k` | 指定した行列の読み出し関数を返す |
| `v.assay_array_at k`、`v.assay_at k` | 選択後の測定行列を 1 枚だけ配列にする |
| `realize_experiment v` または `v.as_experiment` | 選択後の全測定を配列にして `summarized_experiment` を返す |

`ExperimentViews` の `e.as_view` または `view_experiment e` で既存の[実験](README.md)からも作れる。
`AssayViews` の `e.delayed_assay k` は通常の実験や `single_cell_experiment` でも使える。
数値行列を作らずに、`take_samples`、`take_features`、`align_samples`、`align_features`、
`with_row_data`、`with_col_data` も適用できる。選択後の軸に同じ ID が繰り返し現れる場合はエラーになる。

`combine_samples` で列をつなぐときは、右側の行を左側の ID の順に揃える。
`combine_features` で行をつなぐときは、列を揃える。測定番号は同じ位置同士を合わせる。
両方の測定数と共有する軸の注釈は一致する必要がある。行リストからの追加と置換には `add_assay`、`with_assay_at` を使える。
通常の実験を一緒につなぐときは、
先に `view_experiment` で変換しておく。

## 主成分分析

上の `assay_pca` と `project_assay` は 2 枚目だけを使う。
`experiment_view` の PCA は既定で 64 行ずつ長い方の軸を分ける。
分割幅を変える場合は `annotated_pca(block_size=8,v.row_data,v.col_data,v.delayed_assay 1)`
と書ける。[結果型とオプション](pcatools.md)は配列版と共通。
`parallel_assay_pca` は繰り返しの並べ替えに使う測定行列 1 枚を配列に変換する。
