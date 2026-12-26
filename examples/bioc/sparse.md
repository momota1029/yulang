# 疎行列を読み、選んだ部分だけを取り出す

4 本の測定経路を 3 地点で観測したとする。記録のない位置は 0 とする。
経路 2、地点 0 の値は 1 と 2 の 2 件あるので、同じ位置に足し込む。

```yulang
use std::bioc::sparse::*

my m = sparse_matrix 4 3 [2,0,0,3,2] [0,2,1,2,0] [1.0,3.0,-4.0,5.0,2.0]
say m.nnzero
say m.row_sums
say m.col_means
say: m.block [3,2] [0,2]
```

```text
4
[-1.0, 0.0, 3.0, 5.0]
[0.75, -1.0, 2.0]
[[0.0, 5.0], [3.0, 0.0]]
```

ゼロも平均の分母に入る。欠測値を区別する用途ではマスクを別に持つ。
[実行例](sparse.yu)は、構造体を `fold []` で集める方法と、非常に長い列の扱いも示す。

## 座標と圧縮列

[Matrix の疎行列](https://stat.ethz.ch/R-manual/R-devel/library/Matrix/html/sparseMatrix.html)
と [SparseArray](https://bioconductor.org/packages/release/bioc/html/SparseArray.html)
のうち、有限実数の 2 次元行列で背景値がゼロの場合を扱う。
Yulang 内の位置はすべて **0 始まり**。`compressed_matrix` は列ごとに非ゼロ要素を格納する。

| 入力 | 構築関数 |
| --- | --- |
| 行数、列数、行位置、列位置、値 | `sparse_matrix n p rows cols values` |
| `sparse_entry {row:i,col:j,value:x}` の列 | `from_sparse_entries n p entries` |
| 既に圧縮された列 | `sparse_columns n p ptr rows values` |
| 密な行列 | `sparsify` は `list (list float)`、`sparsify_array` は `array (array float)` |
| `MatrixSource` の読み出し関数 | `compress_matrix source`。全要素を列の順に一度ずつ読む |

- `sparse_matrix` と `from_sparse_entries` は重複した位置を入力順に集計し、ゼロを省く。
  `m.sparse_entries` で圧縮後の座標と値を取り出せる。
- `m.col_ptr`、`m.row_index`、`m.values` はいずれも `array`。
  列 `j` は `col_ptr[j]` 以上 `col_ptr[j+1]` 未満の位置に対応する。
  `sparse_columns` には、各列内で行位置が狭義単調増加し、値がすべて非ゼロの配列を渡す。
  `ptr` は長さ `p+1` の非減少列で、最初が 0、最後が `nnzero m` になる。
  構造体を直接作ると構築関数の検査を通らない。
- 列数と非ゼロ数に比例する領域を使う。`sparse_value i j m` は列内で二分探索する。
  `m.block rows cols` は選んだ部分だけを密にする。`m.realize` は行列全体の領域を必要とする。
- 空の軸を保つには寸法付きで構築する。`sparse_matrix 0 3 [] [] []` を転置すると 3 行 0 列になる。
  空の行リストを `sparsify` に渡した場合は 0 行 0 列として扱う。

## 演算

| 操作 | 呼び方 |
| --- | --- |
| 転置 | `m.sparse_transpose` |
| 順序と重複を保つ切り出し | `m.sparse_subset rows cols`、`m.sparse_take_rows rows`、`m.sparse_take_cols cols` |
| 行方向、列方向の連結 | `a.sparse_rbind b`、`a.sparse_cbind b` |
| 和と行列積 | `a.sparse_add b`、`a.sparse_product b` |
| ベクトルとの積と転置積 | `m.matvec x`（`sparse_matvec x m`）、`m.crossprod x`（`sparse_crossprod x m`） |
| 遅延計算、ブロック処理 | `m.delayed_sparse`、`m.map_row_blocks`、`m.fold_row_blocks`、`m.map_col_blocks`、`m.fold_col_blocks` |
| [分割して計算する SVD と PCA](decomposition.md) | `run_svd(m)`、`run_pca(m)`、[PCAtools 形式](pcatools.md)の `pca_source(m)` |

`row_sums`、`row_means` と `matvec` は、列を左から走査し、行ごとに和と丸め誤差の
補正値を持つ。途中で有限値に収まらない場合は、転置して行単位で再計算する。
作業領域も結果も行数に比例するので、行数が極端に大きいときは必要な行を先に絞る。
`sparse_add` は各列の二つの行番号列を順に突き合わせ、相殺した位置は残さない。
行列積では出力 1 列分の積を集めてから
重複をまとめるので、入力が疎でも出力や途中の項が多くなる場合がある。

## 非ゼロ要素がある行と列だけを取り出す

`std::bioc::compact` の `SparseAxes` は、元の位置を昇順で返す。
`nonempty_rows m`、`nonempty_cols m` は片方だけ、`compact_sparse m` は両方の位置と切り出した疎行列を返す。
同じ座標に加えた値が相殺したときは、その座標を数えない。

```yulang
use std::bioc::sparse::*
use std::bioc::compact::*

my m = sparse_matrix 6 4 [4,1,0,0] [0,3,2,2] [3.0,2.0,-1.0,1.0]
my a = m.compact_sparse
say a.rows
say a.cols
say a.data.realize
```

```text
[1, 4]
[0, 3]
[[0.0, 2.0], [3.0, 0.0]]
```

`a.data` の位置 `(i,j)` は元の `(a.rows[i],a.cols[j])` に当たる。全要素がゼロなら 0 行 0 列になる。
空行も 1 観測に数えるときは、[分解](decomposition.md)に元の `m` をそのまま渡す。
`a.data` から中心を求めると観測数が変わり、別の結果になる。

## ゼロを含めて集計する

[sparseMatrixStats](https://bioconductor.org/packages/release/bioc/html/sparseMatrixStats.html)
に対応する集計は、`m.row_sums` や `m.col_quantiles [0.25,0.75]` のように密行列と同じ名前でも呼べる。
関数で呼ぶときは最後に行列を渡す。

| 行ごと | 列ごと | 内容 |
| --- | --- | --- |
| `sparse_row_nonzeros` | `sparse_col_nonzeros` | 非ゼロ要素の個数 |
| `sparse_row_counts x` | `sparse_col_counts x` | 指定値の個数 |
| `sparse_row_sums`、`sparse_row_means` | `sparse_col_sums`、`sparse_col_means` | 合計、平均 |
| `sparse_row_vars`、`sparse_row_sds` | `sparse_col_vars`、`sparse_col_sds` | 標本分散、標準偏差 |
| `sparse_row_mins`、`sparse_row_maxs` | `sparse_col_mins`、`sparse_col_maxs` | 最小値、最大値 |
| `sparse_row_ranges` | `sparse_col_ranges` | 最小値と最大値の組 |
| `sparse_row_medians`、`sparse_row_iqrs` | `sparse_col_medians`、`sparse_col_iqrs` | 中央値、四分位範囲 |
| `sparse_row_mads` | `sparse_col_mads` | 絶対偏差の中央値の 1.4826 倍 |
| `sparse_row_quantiles ps` | `sparse_col_quantiles ps` | R の type 7 の分位点 |
| `sparse_row_ranks` | `sparse_col_ranks` | 平均順位。すべての位置を含む密な行列を返す |
| `sparse_row_weighted_means ws` | `sparse_col_weighted_means ws` | 非負の重みによる平均 |
| `sparse_row_log_sum_exps` | `sparse_col_log_sum_exps` | 最大値を基準にした指数和の対数 |

ゼロの並びを順位の計算に含める。分散と標準偏差には 2 個以上、平均・範囲・分位点には 1 個以上の
観測値が必要。すべてゼロでも、軸の長さが正なら観測値は存在する。
重み付き平均は、行方向なら列数、列方向なら行数と同じ長さの重みを受け取る。
ゼロの位置も重みの合計に含め、少なくとも一つの正の重みを必要とする。
指数和ではゼロの個数を使ってその寄与を加える。
[重み付きの分散、中央値、順位と位置の指定](summaries.md)にも対応する。

自作の関数を適用する `m.summarize_rows f` と `m.summarize_cols f` には
それぞれ 1 行または 1 列を展開して渡す。

## Matrix Market と交換する

[Matrix Market の座標形式](https://math.nist.gov/MatrixMarket/formats.html)は
ファイル内だけ **1 始まり**。`matrix_market` は圧縮行列を `real general` の文字列にし、
`parse_matrix_market` が読み戻す。

```yulang
use std::bioc::sparse::*
use std::bioc::matrix_market::*

my m = sparsify [[1.0,0.0,2.0],[0.0,3.0,0.0]]
my text = matrix_market m
say text.trim
say: (parse_matrix_market text).realize
```

```text
%%MatrixMarket matrix coordinate real general
2 3 3
1 1 1.0
2 2 3.0
1 3 2.0
[[1.0, 0.0, 2.0], [0.0, 3.0, 0.0]]
```

- CLI でファイルを扱う場合、`read_mtx path` と `write_mtx path m` が `std::text::path::path` を受ける。
  `read_mtx` はテキストを分割して読み、座標をそろえてから列を圧縮する。
  `write_mtx` はテキスト全体をメモリに置く。圧縮ファイルの展開は行わない。
- `real`・`integer`・`pattern` を読み、値を `float` にする。`pattern` は各記録を 1 とする。
  `general`、下三角の `symmetric`、対角を除いた下三角の `skew-symmetric` を扱う。
  複素数、`hermitian`、密な `array` 形式には対応しない。
- 座標は整数で読み、値を `float` の精度に丸める。ファイルに行・列の名前や注釈は含まれない。
  対応する注釈表は別に保存する。[R の Matrix 側](https://stat.ethz.ch/R-manual/R-devel/library/Matrix/html/externalFormats.html)
  では `writeMM`、`readMM` で交換できる。

[分割出力](exchange.md#matrix-market-の座標)では列位置を次の断片へ引き継ぎ、
出力全体を保持せずに書き出せる。[HDF5 の圧縮行列との変換](hdf5.md)も参照。

### 行と列を指定して読み込む

`parse_matrix_market_subset rows cols text`、ファイルでは `read_mtx_subset rows cols path` に
0 始まりの行位置・列位置を渡す。選択順と重複を保ち、空の選択も許す。
ファイル内で同じ位置にある値を入力順に足してから、選択した回数だけ並べる。

```yulang
use std::bioc::sparse::*
use std::bioc::matrix_market::*

my text = "\u{25}\u{25}MatrixMarket matrix coordinate integer general\n50000 70000 3\n1 7 2\n30 1 3\n1 7 6\n"
my m = parse_matrix_market_subset [29,0,29] [6,0] text
say: m.realize
```

```text
[[0.0, 3.0], [8.0, 0.0], [0.0, 3.0]]
```

入力は最後まで読み、選択外を含めて記録数、座標、値、対称形式の三角部分を検査する。
選択外の値の合計は計算しない。元の列数に比例する列ポインタは不要で、
選択した軸の位置、対象の座標記録、重複を展開した出力に応じて領域を使う。
文字列を渡すときは、その文字列を置く領域も要る。

### ファイルを 1 回読んで集計する

`fold_mtx path z step` は結果を `{rows,cols,records,state}` にまとめる。
`records` は見出しで指定された記録数で、対称成分を補う前の数。`state` は初期値 `z` から
`step 状態 座標` を順に適用した結果。`fold_matrix_market text z step` は同じ処理を文字列に使う。

```yulang
use std::bioc::sparse::*
use std::bioc::matrix_market::*

my text = "\u{25}\u{25}MatrixMarket matrix coordinate integer symmetric\n3 3 2\n2 1 5\n3 3 2\n"
my add (count,total) (e: sparse_entry) = (count+1,total+e.value)
my r = fold_matrix_market text (0,0.0) add
say: (r.rows,r.cols,r.records,r.state)
```

```text
(3, 3, 2, (3, 12.0))
```

`sparse_entry` の `row` と `col` は 0 始まり。明示的なゼロや重複を含め、記録順に値を渡す。
対称・反対称の対角外成分は、その直後に転置位置も渡す。反対称の転置位置では符号を反転する。
重複をまとめた後の非ゼロ数が要る場合は `(read_mtx path).nnzero` を使う。

`fold_mtx` が保持する入力は読み込み中の断片と未完の行で、ほかに集計状態の領域が要る。
途中で終了すると残りの行の検査も行われない。入力エラーより前に実行した処理の効果は残る。
累積値に `opt` を使う場合は、[現在の処理系の制約](../../notes/verification/2026-12-23-streaming-bioc.md#初期値の型を決める位置)も参照。
