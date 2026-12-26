# ID付きの行列と主成分分析

部屋ごとの測定値を列に並べたところ、別の表にある部屋名の順番と食い違ったとする。
`std::bioc`を使えば、IDを手がかりに部屋名を測定値の順に並べてから比較できる。
数値の列と文字列の列を一つの表で扱うには[データフレーム](./dataframes.md)を参照。

## `annotate_samples`で列に注釈を付ける

`summarized`に行のID、列のID、数値を並べた行のリストを順に渡す。
ここでは各行が測定項目、各列が1回の測定に対応する。測定値は0番の行列に入る。

```yulang
use std::bioc::*

my log = summarized ["level","echo"] ["01","1","3"] [[60,72,64],[7,9,5]]
my rooms = [["key","room"],["3","Hall"],["1","Studio"],["01","Hall"]]
my joined = log.annotate_samples rooms
say joined.sample_annotations
say: joined.assay_at 0
```

```text
[[id, room], [01, Hall], [1, Studio], [3, Hall]]
[[60.0, 72.0, 64.0], [7.0, 9.0, 5.0]]
```

`rooms`の先頭行は見出し、先頭列は照合用のIDである。
IDは文字列なので`"01"`と`"1"`は別の測定を指す。
測定値の順序を保ったまま、部屋名が元の列の順に並ぶ。

行に単位などの注釈を付けるには`annotate_features`を使う。
どちらの操作でも、二つの表でIDの集合が一致する必要がある。IDの不足、余分なID、重複はエラーになる。
注釈の表を丸ごと置き換えるには`with_row_data`か`with_col_data`を使う。
複数の行列を扱う例は[別表の注釈をIDで結ぶ](https://github.com/momota1029/yulang/blob/main/examples/bioc/annotations.md)にある。

## 列をグループ分けし、`subset_ids`で順序を指定する

注釈の表の第0列はIDである。第1列の部屋名でグループ分けし、Hallの2回分を逆順に取り出す。

```yulang
use std::bioc::*

my log = summarized ["level","echo"] ["01","1","3"] [[60,72,64],[7,9,5]]
my rooms = [["key","room"],["3","Hall"],["1","Studio"],["01","Hall"]]
my joined = log.annotate_samples rooms
my groups = joined.sample_groups_at 1
say groups.levels
say groups.indices
my chosen = joined.subset_ids ["echo"] ["3","01"]
say chosen.sample_annotations
say: chosen.assay_at 0
```

```text
[Hall, Studio]
[[0, 2], [1]]
[[id, room], [3, Hall], [01, Hall]]
[[5.0, 7.0]]
```

`levels`にはグループ名が初出順に並ぶ。`indices`には元の列の位置が0始まりで入る。
`subset_ids`に行のID、列のIDの順で渡すと、指定した順に注釈と測定値がそろう。
行全体や列全体を並べ替えるには`align_features`と`align_samples`を使う。
片方の軸だけで一部のIDを選ぶには`select_feature_ids`か`select_sample_ids`を使う。

## `sparse_matrix`でゼロ以外の値を記録する

カウンターごとの回数を行に、集計した時間帯を列に取る。
行数、列数、行位置のリスト、列位置のリスト、値のリストを順に渡す。
位置`(2, 0)`には2件の記録があり、足すと3になる。

```yulang
use std::bioc::sparse::*

my m = sparse_matrix 3 2 [0,2,2,1] [0,0,0,1] [3.0,1.0,2.0,6.0]
say m.nnzero
say m.col_ptr
say m.row_sums
say m.col_means
say: m.block [2,1] [1,0]
```

```text
3
[0, 2, 3]
[3.0, 6.0, 3.0]
[2.0, 2.0]
[[0.0, 3.0], [6.0, 0.0]]
```

`nnzero`は集計後にゼロ以外の値が入っている位置の数で、ここでは3になる。
圧縮した列の開始位置と最後の列の終端は`col_ptr`に入る。
第0列は位置0と1、第1列は位置2を使う。
省略した位置はゼロとして扱い、`col_means`で平均を取るときも分母に含める。欠測とは区別したい場合、マスクを別に持つ。

## 疎行列を足し、`block`で長方形の範囲を取り出す

2か所の回数を訂正する。位置`(0, 0)`の3を取り消し、`(2, 1)`に4を加える。

```yulang
use std::bioc::sparse::*

my m = sparse_matrix 3 2 [0,2,2,1] [0,0,0,1] [3.0,1.0,2.0,6.0]
my d = sparse_matrix 3 2 [0,2] [0,1] [-3.0,4.0]
my sum = sparse_add m d
say sum.nnzero
say: sum.block [2,0,2] [1,0]
```

```text
3
[[4.0, 3.0], [0.0, 0.0], [4.0, 3.0]]
```

和の行列でもゼロ以外の値は3か所にある。
`block`は指定した行と列の組み合わせだけを密な行列にする。位置は繰り返し指定できる。
`[2,0,2]`で先頭と末尾に同じカウンターを置き、`[1,0]`で時間帯の順を逆にした。
`realize`は全体を密な行列にするだけのメモリがあるときに使う。
圧縮列からの構築や行列積は[疎行列の読み方と演算](https://github.com/momota1029/yulang/blob/main/examples/bioc/sparse.md)を参照。

## `loading_profile`で主成分を比較する

主成分分析（PCA）では、測定値のばらつきを新しい軸で表す。
各項目が一つの軸に持つ符号付きの重みを負荷量という。
`assay_pca`で主成分を二つ求め、`loading_profile`で両方の軸を比較するための項目を二つ選ぶ。

```yulang
use std::bioc::*
use std::bioc::pcatools::*

my data = summarized ["level","echo","noise"] ["a","b","c","d"]
    [[-1,1,0,0],[0,0,-2,2],[1,-1,0,0]]
my fit = assay_pca(rank=just 2,0,data)
my table = fit.loading_profile [0,1] 2
say table.components
say table.features
say table.contributions
say table.covered
```

```text
[PC1, PC2]
[echo, level]
[[100.0, 0.0], [0.0, 50.0]]
[100.0, 50.0]
```

成分の番号`[0,1]`は第1主成分と第2主成分を指す。最後の`2`は表示する項目数である。
選んだ軸で負荷量を二乗して足し、合計が大きい項目から並べる。
`level`と`noise`は同点なので、入力で先に出た`level`が残る。

`contributions`の各列は、その軸で各項目の負荷量を二乗し、**分析に残った全項目**の二乗和で割った百分率である。
`covered`は表示分の合計で、選んだ2項目が第1主成分の二乗和の100%、第2主成分の50%を占める。
一方、`percent`は各主成分が全体の分散のどれだけを説明するかを示す。

## Yumarkに得点図と負荷量の図を置く

`std::mark::pcatools::*`を読み込むと、[Yumarkの文書](./documents.md)に図を置ける。
[部屋の響きを比べる入門記事](./first-chart.md)から試すか、[2ページのレポートの原稿](https://github.com/momota1029/yulang/blob/main/examples/yumark_statistics/pcatools_profile.yu)を開いてみよう。

| レポートで使う式 | 図の読み方 |
| --- | --- |
| `fit.biplot_layer edge 1 (just 2) 0 1 0` | 横軸が第1主成分、縦軸が第2主成分。注釈の列を0から数え、1で色と囲み、2で記号を決める。最後の0で負荷量の矢印を省く。 |
| `geom_encircle(s_shape=0.65, expand=0.032)` | 同じグループの点を追いやすくするために線で囲む。囲み線に信頼水準の意味はない。 |
| `fit.loading_map [0,1,2] 5` | 3軸で同じ5項目を並べ、負荷量の符号と大きさを比べる。 |
| `fit.contribution_plot [0,1,2] 5` | 同じ項目の負荷量を二乗して内訳を比べる。淡色の部分は残りの項目を表す。 |
