# 別表の注釈を ID で結び、順序を指定して取り出す

[実行例](annotations.yu)には、測定器の単位と地点ごとの区分を後から追加する例がある。
`std::bioc` では、表の先頭行を見出し、先頭列を ID として扱う。ID は空でない文字列で、
`01` と `1` は別の ID になる。列名や値を式として評価しない。

## 追加と置き換え

`feature_annotations e` と `sample_annotations e` で現在の表を取得する。
`e.feature_annotations` と `e.sample_annotations` でも同じ表を読める。

| 操作 | 行側の特徴量 | 列側のサンプル |
| --- | --- | --- |
| ID を照合して列を追加 | `e.annotate_features table` | `e.annotate_samples table` |
| ID を照合して表を置き換え | `e.with_row_data table` | `e.with_col_data table` |
| 注釈の列位置でグループ分け | `e.feature_groups_at field` | `e.sample_groups_at field` |
| ID の部分列を指定 | `e.select_feature_ids ids` | `e.select_sample_ids ids` |
| 全 ID の順序を変更 | `e.align_features ids` | `e.align_samples ids` |

追加と置き換えでは、ID の集合が一致している必要がある。並び順と ID 列の名前は異なってよい。
追加では、左の表にある ID 列を維持し、右の表の 2 列目以降を並べる。
同名の列の上書き、足りない ID、余分な ID、重複した ID はエラーになる。
右の表が ID 列だけでも照合する。

```yulang
use std::bioc::*
my x = summarized ["rate"] ["01","1","3"] [[4,6,8]]
my zones = [["site","zone"],["3","east"],["01","east"],["1","west"]]
my e = annotate_samples zones x
my groups = sample_groups_at 1 e
say groups.levels
say: (e.take_samples groups.indices[0]).assay_at 0
say: (e.subset_ids ["rate"] ["3","01"]).sample_annotations
```
```text
[east, west]
[[4.0, 8.0]]
[[id, zone], [3, east], [01, east]]
```

列位置は 0 始まり。`levels` は値の初出順、`indices` は同じ値を持つ元の位置を表す。
ID 以外の列では空文字も一つの値として扱う。
`subset_ids rows cols e` は両方の ID を指定し、すべての測定行列を同じ順に取り出す。
空の選択も可能。結果の ID は重複できない。
[遅延行列を持つ実験](views.md)では、注釈の取得・追加・グループ分け・選択のために
測定行列を読み出すことはない。

## 注釈の値で測定をまとめる

`std::bioc::views` では、群を区別する列の位置を指定する。次の例では、測定の列順が
`x, y, z, k`、地域の順が `B, A, A, B` なので、結果の列は `B, A` の順になる。

```yulang
use std::bioc::*
use std::bioc::views::*
use std::stats::*
my e = experiment [["id","unit"],["p","m"],["q","m"],["r","s"]]
                   [["id","zone"],["x","B"],["y","A"],["z","A"],["k","B"]]
                   [[2.0,6,8,4],[6.0,8,4,2],[7.0,3,5,1]]
my by_zone = e.sum_samples_by 1
say by_zone.sample_annotations
say: by_zone.assay_at 0
say: (by_zone.summarize_features_by 1 median).assay_at 0
```

```text
[[id, size], [B, 2], [A, 2]]
[[6.0, 14.0], [8.0, 12.0], [8.0, 8.0]]
[[7.0, 13.0], [8.0, 8.0]]
```

| 群ごとの集計 | サンプルをまとめる | 測定項目をまとめる |
| --- | --- | --- |
| 合計 | `sum_samples_by field` | `sum_features_by field` |
| 平均 | `mean_samples_by field` | `mean_features_by field` |
| 関数 `f` を指定 | `summarize_samples_by field f` | `summarize_features_by field f` |

結果は `experiment_view` で、元の測定行列をすべて同じ順で持つ。まとめた軸は群の値を
ID、件数を `size` とする。このため群の値が空文字なら中止する。もう一方の軸は注釈も
そのまま保つ。読み出すときに、該当する群の測定値を元の順序で `f` に渡す。
`f` は有限値を一つ返す。繰り返し使う場合は `realize_experiment` で一度に計算できる。

## 座標と別の測定表を持つとき

`std::bioc::single_cell` の `single_cell_experiment` にも同じ操作を使える。
注釈の変更と特徴量の選択は主たる実験だけに作用する。サンプルの選択では主たる実験の列、
座標の行、別の実験の列を一緒に動かす。別の実験が持つ固有の注釈は保持する。

- `s.with_reduced_dim_at i ids coords` は座標を ID で整列して位置 `i` に入れる。
  `s.select_reduced_dims indices` は指定した順序で座標を選ぶ。
- `s.with_alt_exp_at i other` は別の実験の列をサンプル ID で整列して置き換える。
  `s.select_alt_exps indices` は指定した順序で別の実験を選ぶ。

変更後の値を返し、元の実験は保持する。座標や別の実験をすべて取り除く場合は
それぞれの選択に `[]` を渡す。

## 同じ地点で何度も記録したとき

`std::bioc::multi_assay` で対象を地点、観測を記録とする。
`m.annotate_primaries table` は地点の表に列を追加し、`m.with_primary_data table` は表を置き換える。
`m.select_primary_ids ids` は指定した地点順に観測をまとめる。地点内の順序は元のまま。
観測のない地点にも `primary_counts` に 0 が残る。

`m.primary_data_at i` は観測に対応する地点の行を反復も含めて返す。
`m.annotated_experiment_at i` は地点の ID 以外の列を各観測に追加した実験を返す。
このとき一意な観測 ID を保つので、同じ地点で測った値を個別に取り出せる。
実行例の最後の 2 行では、地点 `3` の記録がなく、地点 `1` には `r1` と `r3` がある。

[実行結果](annotations.yu)

```text
[[id, unit], [rate, Hz], [gain, dB]]
[[id, zone], [01, east], [1, west], [3, east]]
[[0, 2], [1]]
[[8.0, 2.0]]
[[30.0, 31.0], [10.0, 11.0]]
[[0], [2]]
[[id, zone], [r1, west], [r3, west]]
```
