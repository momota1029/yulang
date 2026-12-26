# 必要な部分だけ読む行列と標準化

[実行例](sources.yu)では観測ごとに 1 行、測定の種類ごとに 1 列を使う。
[一覧](README.md)の行列集計と同じ関数を、読み出し関数や[疎行列](sparse.md)の上でも使える。

## 読み出しの合成と集計

`std::bioc::delayed` を開くと、`MatrixSource` を実装した型に `MatrixView` のメソッドが使える。
`as_delayed m` で読み出し関数を持つ値に変換し、`m.delayed_subset`、`m.delayed_map`、
`m.delayed_transpose` をつなげられる。`m.block` は位置を指定した範囲、`m.realize` は全要素を読む。
連続した長方形を読むときは `matrix_region top left height width m` を使う。
左上は 0 始まりで、後ろの二つは行数と列数を表す。高さが 0 なら空のリスト、
幅が 0 なら指定した行数だけ空の行を返す。どちらの軸も範囲外はエラーになる。
疎行列では列ごとに先頭の位置を一度探し、そこから下に向かって読む。

```yulang
use std::bioc::delayed::*
use std::bioc::sparse::*
my m = sparse_matrix 50000 3 [40000,40001] [1,2] [7.0,3.0]
say: m.matrix_region 40000 1 2 2
```
```text
[[7.0, 0.0], [0.0, 3.0]]
```

読み出しと `delayed_map`、`delayed_zip` の変換には、同じ位置なら何度でも同じ値を返す純粋な関数を使う。
集計途中の値を残したいときは `fold_col_blocks` や `fold_row_blocks` の状態として渡す。

```yulang
use std::bioc::delayed::*
use std::bioc::sparse::*

my a = sparse_matrix 50000 3 [1,40000,2] [0,1,0] [4.0,7.0,1.0]
my b = a.delayed_subset [1,2,40000] [1,0,1]
say: b.row_sums
say: b.col_medians
say: b.row_ranks
```

```text
[4.0, 1.0, 14.0]
[0.0, 1.0, 0.0]
[[1.5, 3.0, 1.5], [1.5, 3.0, 1.5], [2.5, 1.0, 2.5]]
```

`summarize_source_rows f m` と `summarize_source_cols f m` は 1 行または 1 列をリストとして
`f` に渡す。遅延行列なら `b.summarize_rows f`、`b.summarize_cols f` とも書ける。
[行・列の集計](README.md)の全 15 組のメソッドが使える。
[DelayedMatrixStats](https://bioconductor.org/packages/release/bioc/html/DelayedMatrixStats.html)
と同様の集計でも、ここでは指定した軸の各要素を読む。非ゼロ位置だけで集計できる疎行列には、
直接 `a.col_sums` などを呼ぶ方が読み出し回数が少ない。

`map_col_blocks size f m` は列を左から最大 `size` 本ずつ読み、`f start block` の結果を順に返す。
`fold_col_blocks size seed step m` は同じ順に `step state start block` で状態を更新する。
`start` は 0 始まりの列位置。ブロックの行列は元の向きを保つ。行方向の
`map_row_blocks`、`fold_row_blocks` とも、分割する軸の長さが 0 ならコールバックは呼ばない。
`size` は正の整数を指定する。

空のリストから始めるときも、集計関数が返す要素の形が一つに決まれば、初期値の型注釈を省ける。
次の例では、開始位置と列和の組を保存する。最後のブロックに残った 1 列も同じ関数で扱える。
`+` の結果はリストになる。添字で繰り返し使うときは、集計が済んでから `[.. $parts]` で配列にまとめる。

```yulang
use std::bioc::delayed::*
use std::bioc::matrix::*
struct summary {start:int, totals:list float}
my a = delayed 3 5: \i j -> 1.0*(i*10+j)
my collect xs i rows = xs+[summary {start:i,totals:rows.col_sums}]
my $parts = []
&parts = a.fold_col_blocks 2 $parts collect
say: $parts.map (\x -> (x.start,x.totals))
my indexed = [.. $parts]
say: indexed[2].totals
```

```text
[(0, [30.0, 33.0]), (2, [36.0, 39.0]), (4, [42.0])]
[42.0]
```

状態を次の処理へ持ち越さない場合は、`my parts = a.fold_col_blocks 2 [] collect` の 1 行で同じリストが得られる。

## 二つの行列を組み合わせる

`delayed_zip f a b` または `a.delayed_zip f b` は同じ形の行列から同じ位置を読み、
`f` に二つの値を渡す。`delayed_cbind a b` は同じ行数の行列を左右に、
`delayed_rbind a b` は同じ列数の行列を上下につなぐ。選ばれた側の値だけを読む。
ID に従って順番を合わせる場合は[複数の測定と注釈](views.md)を使う。

```yulang
use std::bioc::delayed::*

my a = delayed_rows [[1.0,2.0],[3.0,4.0]]
my b = a.delayed_transpose
say: (a.delayed_zip (\x y -> x-y) b).realize
say: (a.delayed_cbind b).block [1] [0,2]
```

```text
[[0.0, -1.0], [1.0, 0.0]]
[[3.0, 2.0]]
```

## 学習した中心と尺度を使い回す

[ScaledMatrix](https://bioconductor.org/packages/release/bioc/html/ScaledMatrix.html)
に対応する `std::bioc::scaled` では、`scaled_matrix(m)` が標準化した遅延行列を返す。
`fit_column_scale(m)` で変換だけを保存すると、同じ列が同じ順に並ぶ別のデータにも使える。

```yulang
use std::bioc::delayed::*
use std::bioc::scaled::*
use std::bioc::sparse::*

my train = sparsify [[1.0,5.0],[3.0,4.0],[5.0,3.0]]
my params = fit_column_scale(train)
my next = sparsify [[7.0,4.0]]
my z = params.apply_columns next
say: params.centers
say: params.scales
say: z.realize
say: (params.restore_columns z).realize
```

```text
[3.0, 4.0]
[2.0, 1.0]
[[2.0, 0.0]]
[[7.0, 4.0]]
```

既定で `center=true`、`scale=true`。中心を引いた後、二乗和を行数 − 1 で割った値の
平方根で割る。`center=false` では元の列から同じ分母で尺度を求める。`scale=false` では
割る操作を省く。尺度を求める場合は 2 行以上が必要で、尺度 0 はエラーになる。
`column_scale centers scales` で中心と正の尺度を直接指定することもできる。

`column_scaling` は中心を基準値と差に分け、配列 `origins`、`offsets`、`scales` に保持する。
`apply_columns` は基準値、差の順で引いてから尺度で割り、`restore_columns` は逆順に計算する。
`params.centers` は表示用に基準値と差を足した値で、丸めが起こり得る。
`fit_column_scale` は各列を 1 回読み、変換は行列の読み出し時に適用する。再度呼ぶときも同じ
位置から同じ値を読み出せる入力を使う。

## 中心と尺度を適用したままベクトルを掛ける

`std::bioc::products` の `column_products t m` は、変換後の行列を `Z` とすると、
`Zv` と `Zᵀw` を繰り返し計算できる `matrix_operator` を返す。
`ColumnProducts` を使えば `m.column_products t` とも書ける。行数は `op.rows`、列数は `op.cols`。

```yulang
use std::bioc::sparse::*
use std::bioc::scaled::*
use std::bioc::products::*

my m = sparse_matrix 4 2 [1,3,0,1] [0,0,1,1] [2.0,6.0,-4.0,8.0]
my t = column_scale [2.0,1.0] [2.0,0.5]
my op = m.column_products t
say: op.matvec [1.0,0.25]
say: op.crossprod [1.0,-2.0,3.0,0.0]
```

```text
[-3.5, 3.5, -1.5, 1.5]
[-4.0, -44.0]
```

関数では `operator_matvec v op` と `operator_crossprod w op` を使う。
`v` は列数、`w` は行数と同じ長さの有限なベクトルを渡す。

疎行列なら、格納した値を変換した配列と、ゼロを変換した列ごとの値を保持する。
各積は、通常は行数・列数・非ゼロ数の和に比例する回数で要素をたどる。
共通部分の計算でオーバーフローした場合は、影響した出力だけ各位置を参照して計算し直す。
遅延行列なら、掛けるたびに 1 行または 1 列ずつ全要素を読む。
[学習後の射影](decomposition.md)も、疎行列を直接渡すとこの積を使う。
