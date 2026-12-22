# 表を整えて予測を評価する

[統計ライブラリの入口](README.md) ／ [店舗ごとの交差検証](preparation.yu)

## 生の表の操作　`std::stats::frame`

`delimited` で読んだ `list (list str)` を使う。先頭は見出し行。
`data_rows table` で見出しを外す。行番号は最初のデータ行を 0 とし、見出しを数えない。
元の表は保持される。`std::stats::methods` の `TableOperations` では表をドットの左に置く。

```yulang
use std::stats::table::*
use std::stats::methods::*

my visits = delimited "," "id,price\nb,8\na,10\nb,4"
my labels = delimited "," "id,area\na,西\nb,東"
my t = visits.left_join "id" labels
say: (t.sort_rows "price").select_columns ["area","price"]
say: t.format_delimited ","
```

| 操作 | 関数と結果 |
| --- | --- |
| 列 | `select_columns names t` は指定順。`rename_column old name t` は改名。`with_column name values t` は同名の列を置換し、新規の列は右に追加 |
| 行 | `filter_rows mask t`、`take_rows ids t` は見出しを保つ。`sort_rows name t` は欠損のない数値列で安定な昇順 |
| 選別 | `drop_missing names t` は指定列のどれかが空欄・`NA` なら除く。`distinct_rows names t` は指定した列の組ごとに先頭を残す |
| 連結 | `bind_rows a b` は同じ列名の集合を左の列順にそろえる。`bind_columns a b` は同じ行数で列名が重ならない場合に使う |
| 対応 | `match_keys reference queries` は最初に一致する位置の列。一致なしは `-1` なので、該当行を除いてから `gather` に渡す |
| 書き出し | `format_delimited sep t` は単一の ASCII 区切り文字を使い、全欄を二重引用符で囲み、行末に LF を置く |

結合は `left_join "id" a b` のように同名のキー列を一つ指定する。キーは生の文字列で比較するため、
空欄どうし、`NA` どうしも一致する。必要なら先に `drop_missing` を使う。
キー以外の同名列があれば先に `rename_column` で分ける。

- `inner_join` は左右で一致した行の全組を、左の行順、その中で右の行順に返す。
- `left_join` は右に一致がない行も残し、追加欄を空にする。`full_join` は右にしかない行を末尾に足す。
- `semi_join` は右に一致がある左行、`anti_join` は一致がない左行を返す。右の重複で行数は増えない。

`pivot_longer ids key value t` は `ids` 以外の列を、各行の中で左から順に縦に並べる。
`pivot_wider id key value t` は識別子 1 列とキーの初出順に横へ戻す。
書き込む値がない欄は空文字とする。同じ欄に 2 回書こうとすると、最初の値が空文字でもエラーになる。

```yulang
use std::stats::frame::*

my t = [["id","朝","夕"],["A","2","3"],["B","5",""]]
my long = pivot_longer ["id"] "時間" "件数" t
say long
say: pivot_wider "id" "時間" "件数" long
```

## 欠損値と補完　`std::stats::missing`

`numeric_column` の結果の `present` が観測の有無を表す。`MissingValues` のメソッドはこのレコードに使う。

```yulang
use std::stats::*
use std::stats::table::*
use std::stats::methods::*

my train = delimited "," "x,y\n3,7\n5,0\nNA,9"
my test = delimited "," "y,x\n8,NA\n,2\n11,4"
my col = test.numeric_column "x"
say (col.missing_count, col.observed)
my imputer = train.fit_imputer median ["x","y"]
say: imputer.impute_rows test  // [[4.0,8.0],[2.0,7.0],[4.0,11.0]]
say: test.complete_rows ["x","y"]
```

- `missing_count col` は欠損の件数、`observed col` は観測値だけの列。
  `replace_missing value col` は指定値で埋める。`impute_mean col`、`impute_median col` はその列で計算して埋める。
- `forward_fill col` は直前、`backward_fill col` は直後の観測を使う。
  `interpolate_missing col` は両側に観測値のある区間だけを等間隔で線形補間する。
  この 3 関数は解消できなかった欠損を残し、再び `{values,present}` を返す。
- `complete_rows names t` は全指定列に値のある行を数値化し、`{rows,indices}` を返す。
  `gather result.indices y` で目的変数をそろえられる。
- `fit_imputer stat names train` は列ごとに観測値から補完値を一つ求める。全欠損の訓練列はエラーになる。
  `impute_rows fit test` は列名で対応を取り、訓練時と同じ列順で行列を返す。
  交差検証ではこの推定も分割の内側に置く。

### 列の組ごとに欠測を除く

`numeric_columns_at ids t` で複数の数値列を指定順に取り出す。結果の `columns` と `masks` は
いずれも列ごとのリスト。`masks[j][i]` が真のときに限り `columns[j][i]` を観測値として使う。
`PairwiseStatistics` の各メソッドは、二つの列に値がそろった行だけを拾い、列の組ごとに計算する。

```yulang
use std::stats::methods::*

my t = [["x","y","z"],["1","1",""],["2","NA","5"],["3","3","5"],
        ["4","2","5"],["5","5","5"]]
my cols = t.numeric_columns_at [0,1,2]
my r = cols.pairwise_spearman
say r.n
say: r.estimate 0 1
say: r.estimate 0 2
say: cols.pairwise_covariance.estimate 0 2
```

`x` と `y` がそろう 4 行での順位相関は 0.8 になる。`z` は観測値がすべて 5 なので、
`x` との相関は `nil`、標本共分散は `just 0.0` になる。
`pairwise_matrix` の `n` は組ごとの観測数で、`estimate i j` は値が存在すれば `just` で返す。
`summary` には `n`、`values`、`present` が入る。`present` が偽の位置の 0 は欠測用の仮の値。

| 関数 | 計算 |
| --- | --- |
| `pairwise_covariance cols` | 標本共分散。分母は組ごとの件数から 1 を引いた値 |
| `pairwise_pearson cols` | 積率相関係数 |
| `pairwise_spearman cols` | その組の観測値に平均順位を付け直した後の相関係数 |
| `pairwise_kendall cols` | 両側の同順位を考慮した Kendall の τ-b |
| `pairwise_statistic f cols` | 2 列から `just 値` または `nil` を返す対称な関数 `f` を使う。[件数の下限を指定する例](pairs.yu) |

どの計算も 2 行未満の組は `nil`。`f` には 2 行以上の組の両列を元の行順で渡し、
対角を含む下三角を一度ずつ計算して上三角に写す。
[R の `cor` と `cov`](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/cor.html) の
`pairwise.complete.obs` と同じく、この方法で作った行列は半正定値とは限らない。
全成分に共通の標本を使う場合は `(t.complete_rows_at ids).rows` を先に作る。

## 訓練用と評価用の分割　`std::stats::validation`

`train_test_split seed test_size n` は評価用の件数を整数で指定し、訓練行と評価行をそれぞれ元の順で
`{train,test,seed}` に返す。`time_splits k width gap n` は評価幅 `width` の連続した `k` 区間と、
各回の評価直前に `gap` 行を空けた拡大型の訓練区間の組を `{train,test}` に返す。どちらも中身は行番号。

- `stratified_folds seed k strata` は文字列の各層の中でも全体でも、各分割の件数差を 1 以内に保つ。
  件数が `k` 未満の層はすべての分割に出現できない。
- `group_folds seed k keys` は同じ文字列の行を分割しない。大きい群から件数の少ない分割に入れる。
  同じ大きさの群の順序は乱数で決める。群の大きさにより件数の差は残る。
- どちらも `{seed,values}` を返す。`fold_indices j values` で `j` 番目の `{train,test}` を取り出す。

```yulang
use std::stats::methods::*
use std::stats::metrics::*

my x = [[1],[2],[3],[4],[5],[6]]
my y = [2,3,5,6,8,9]
my ids = [0,1,2,0,1,2]
my train a b test = (a.lm b).predict test
my cv = x.cross_validate ids train rmse y
say (cv.predictions, cv.scores)
say (cv.mean, y.rmse cv.predictions)
```

`Validation` の `rows.cross_predict ids train y` は `cross_predict ids train rows y` と同じ。
`ids` には 0 から連続する 2 分割以上の番号を使う。
`train` は訓練行、訓練時の目的変数、評価行を受け取り、評価行と同じ件数の数値を返す。
予測値は元の行順に戻る。`fold_scores ids score y predictions` は分割別の評価値を返す。
`cross_validate ids train score rows y` は予測値 `predictions`、分割別の `scores` とその単純平均 `mean`、
標本標準偏差 `sd` を返す。分割別の RMSE の平均は全行をまとめた RMSE と異なり得る。
