# 自作の処理に使う部品

`std::bioc` の行列、近傍、クラスタの計算を自分で組み立てるときに使う関数をまとめる。
目的に合う完成した関数は[手引き](README.md)にある。位置は 0 から数え、条件に合わない入力では理由を示して停止する。

## ID と注釈の対応　`std::bioc`

注釈の表は、第 0 行が列名、第 0 列が ID の `list (list str)`。

| 関数 | 結果 |
| --- | --- |
| `annotation_ids table` | 注釈の表の ID。空の ID と重複では停止する |
| `unique_ids ids` | 空と重複がないかを確かめ、そのまま返す |
| `locate_ids wanted ids` | `wanted` の各 ID が `ids` のどこにあるか |
| `permutation_to wanted ids` | 同じ ID の集まりを `wanted` の順に並べる位置 |
| `align_table ids table` | 注釈の行を `ids` の順に並べた表 |
| `extend_annotations current extra` | 行の順が違う別の表の列を、ID で合わせて加える |
| `append_tables a b` | 列名が同じ二つの表を縦につなぐ |
| `id_table ids`、`axis_ids n` | ID だけの注釈の表、`0` から始まる番号の ID |
| `positions n` | `0` から `n-1` までのリスト |
| `paired_map f a b` | 同じ長さの二つのリストの、対応する要素に `f` を使う |
| `flatten rows` | リストのリストをつなぐ |
| `check_assay rows cols values`、`check_index i n` | 測定値の表の形と有限性、位置の範囲を調べる |

```yuami
use std::bioc::{extend_annotations, locate_ids}

my sites = [["site","group"],["a","A"],["b","B"]]
say: locate_ids ["b","a"] ["a","b","c"]
say: extend_annotations sites [["site","height"],["b","20"],["a","15"]]
```

```text
[1, 0]
[[site, group, height], [a, A, 15], [b, B, 20]]
```

## 行・列ごとの統計量

疎行列の列には、ゼロを省いた値だけが並ぶ。`std::bioc::sparse` の次の関数は、
ゼロも含めた長さ `n` と、非ゼロの値のリスト `xs` を受け取る。
`reduce_cols f m` に渡すと、列ごとに `f` の結果を集める。

| 関数 | 結果 |
| --- | --- |
| `total n xs`、`average n xs` | 合計、平均 |
| `sample_variance n xs`、`sample_sd n xs` | 分母が `n-1` の分散と標準偏差 |
| `low n xs`、`high n xs`、`limits n xs` | 最小値、最大値、両者の組 |
| `middle n xs`、`percentiles ps n xs`、`quartile_range n xs` | 中央値、分位点、四分位範囲 |
| `median_deviation n xs` | 絶対偏差の中央値の 1.4826 倍 |
| `log_total n xs` | 指数和の対数 |
| `kth k n xs` | 小さい方から `k` 番目の値 |
| `implicit_ranks n xs` | ゼロの順位と、`xs` の位置から順位を返す関数の組 |

`std::bioc::series` の `product n xs` は積、`std::bioc::scaled` の `rms_rows n xs` は、
二乗和を `n-1` で割った平方根。`sparse_rms m` は後者を列ごとに求める。

密なリストには `std::bioc::matrix` の `endpoints xs`、`order_stat k xs`、`scaled_mad xs`、`log_sum_exp xs`、
値を数える `equal_count x xs`、`has_value x xs`、`all_values x xs` を使う。

```yuami
use std::bioc::sparse::*

my m = sparse_matrix 4 2 [0,2,1] [0,0,1] [3.0,5.0,-2.0]
say: reduce_cols average m
say: reduce_cols (\n xs -> high n xs - low n xs) m
```

```text
[2.0, -0.5]
[5.0, 2.0]
```

## 行列を作る、読む

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `compress n p read` | `std::bioc::sparse` | `read i j` を一度ずつ呼び、ゼロを省いた疎行列 |
| `check_columns n p ptr rows values` | `std::bioc::sparse` | 圧縮列の範囲と行番号の順を調べる |
| `lower_bound xs lo hi key` | `std::bioc::sparse` | 昇順の `xs[lo..<hi]` で、`key` 以上の最初の位置 |
| `integer_bound upper key xs` | `std::bioc::vectors` | 昇順の整数のリストでの位置。`upper` が `true` なら `key` より大きい最初の位置 |
| `transpose_view m`、`source_peak m` | `std::bioc::delayed` | 遅延行列の転置、絶対値の最大値 |
| `make_operator rows cols forward adjoint` | `std::bioc::products` | 積と転置積の関数だけから作る行列。SVD や PCA に渡せる |
| `array_rows columns` | `std::bioc::singular` | 列の並びを、行ごとの `array` に移す |
| `coordinates m`、`point_row m i` | `std::bioc::stability`、`std::bioc::minibatch` | 遅延行列の全行、または 1 行を読み、有限かを調べる |
| `fold_named_blocks names size initial f file` | `std::bioc::files` | 数値の列を `size` 行ずつ読む。`f state first rows` に渡し、最後の状態を返す |
| `line_content line` | `std::bioc::text_input` | 行末の改行だけを除く。空白は残す |
| `real_text x` | `std::bioc::exchange` | 有効数字を 19 桁までにした、ファイル出力用の数値 |

## 近傍、クラスタ、座標

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `range_fold index radius skip row initial f` | `std::bioc::neighbors` | `row` から `radius` 以内の点を順に処理する。`f state distance i` に渡し、位置 `skip` は除く |
| `intersections reference alternative` | `std::bioc::bluster` | 二つの分け方の群と、共通する観測の件数表 |
| `grouped_graph labels graph` | `std::bioc::communities` | 群を頂点にまとめたグラフと群の名前 |
| `unit_count grid`、`unit_distance grid i j` | `std::bioc::som` | 格子の単位の数、二つの単位の間の距離 |
| `default_plan steps n` | `std::bioc::tsne` | 反復回数と観測数から決めた t-SNE の設定 |

```yuami
use std::bioc::neighbors::*

my index = build_index [[0.0,0.0],[3.0,4.0],[1.0,0.0]]
say: range_fold index 2.0 (-1) [0.0,0.0] 0: \count _ _ -> count+1
```

```text
2
```

## PCAtools の図

`std::mark::pcatools` の `axis_name name share` は、成分名に寄与率を添えた軸の題を作る。
`marker symbol tone point radius` は群ごとの記号を描き、7 番目以降の群には番号を使う。
