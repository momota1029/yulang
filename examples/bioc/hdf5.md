# HDF5 との行列の受け渡し

密行列は [Yulang で直接読み書きする](#yulang-で直接読み書きする)か、
独立したコマンドで CSV・TSV に変換する。疎行列は
[範囲を指定して読む](#疎行列のグループを直接読む)か、Matrix Market を介して受け渡せる。
変換ツールに渡すテキストは Yulang の[分割出力](exchange.md)で作れる。

## 変換ツールを選ぶ

[Rust 版](../../tools/bioc/yu-hdf5/Cargo.toml)は Cargo、C コンパイラ、CMake で
ビルドする。既定では HDF5 本体とその高水準 API をビルドし、gzip 圧縮にも対応する。
変換の実行に Python や R は不要。リポジトリのルートで次を実行する。

```sh
out=${CARGO_TARGET_DIR:-target}
cargo build --locked --release --manifest-path tools/bioc/yu-hdf5/Cargo.toml --target-dir "$out"
yulang_matrix_hdf5() { "$out/release/yu-hdf5" "$@"; }
```

既存の HDF5 ライブラリを使う場合は高水準 API を含む開発環境を用意し、
上のビルドに `--no-default-features` を付ける。
[Python 版](../../tools/bioc/hdf5_io.py)を使う場合は Python 3.10 以降、NumPy、h5py を用意し、
代わりに次を実行する。

```sh
yulang_matrix_hdf5() { python3 -B tools/bioc/hdf5_io.py "$@"; }
```

以下はどちらも同じ呼び方になる。出力先は新しいファイル名にする。
ツールは同じディレクトリ内の一時ファイルを閉じてから、既存のファイルを置き換えずに公開する。
Python 版にはハードリンクに対応する場所が必要。テキスト側だけ、ファイル名 `-` で
標準入力・標準出力を選べる。標準出力やシェルの `>` は途中で止まると一部だけ残る。

## Yulang で直接読み書きする

[標準ライブラリ](../../lib/std/bioc/hdf5.yu)の `std::bioc::hdf5` は密行列の
行と長方形を扱う。実ファイルを開くにはネイティブ版の CLI に `hdf5` を付けてビルドする。
C コンパイラと CMake が必要。高水準 API を含む既存の HDF5 とリンクする場合は
`hdf5-system` を選ぶ。通常のビルドと Playground は HDF5 をリンクしない。

[2 行ずつコピーする例](hdf5/copy_blocks.yu)は、観測値、R の `NA`、その他の `NaN` の個数を
順に返す。入力の作成に上で選んだ変換ツールを使う。手元に HDF5Array が書いた
`/measurements` があればそのファイルから始められる。

```sh
cargo build --locked --release -p yu-core --features hdf5 --bin yulang
cli=${CARGO_TARGET_DIR:-target}/release/yulang
dir=$(mktemp -d)
printf ',x,y,z\na,NA,0,1\nb,NaN,-0.0,2\n' |
    yulang_matrix_hdf5 from-text - "$dir/input.h5" --dataset /measurements --hdf5array --distinguish-missing
"$cli" run examples/bioc/hdf5/copy_blocks.yu -- "$dir/input.h5" "$dir/new.h5"
yulang_matrix_hdf5 to-text "$dir/new.h5" - --hdf5array --distinguish-missing
```

```text
(4, 1, 1)
"","x","y","z"
"a","NA",0.0,1.0
"b","NaN",-0.0,2.0
```

`open_h5(path)` と `create_h5(path,rows,cols)` は `h5_table` を返す。
`path` は `std::text::path::path`、`rows` と `cols` は ID のリスト。
名前付き引数の既定は `dataset = "/matrix"` と `hdf5array=false`。
後者を `true` にするとデータの軸と名前を HDF5Array の向きに合わせる。

- `h.rows` と `h.cols` は論理的な行数と列数。`h5_row_ids` と `h5_col_ids` で
  指定した範囲の名前を取り出す。軸に名前がなければ元の位置を文字列にする。
- `h.read_h5_block i stop j end` は行 `[i,stop)`、列 `[j,end)` を 0 始まりで読む。
  `h.read_h5_rows i stop` は全列。`h.fold_h5_blocks size initial step` は最大
  `size` 行ずつ読み、`step state first block` が返した値を次の状態にする。
  `first` は先頭行の位置。行がなければ `initial` を返す。
- `h.read_h5_cols j end` は全行の列 `[j,end)` を読む。
  `h.fold_h5_col_blocks size initial step` は最大 `size` 列ずつ同じ形で集計する。
  `first` は先頭列の位置。列がなければ `initial` を返す。
- `h.fold_h5_tiles height width initial step` は最大 `height` 行 `width` 列ずつ
  左から右へ進み、次の行のまとまりの左端に戻る。`step state i j block` の
  `i` と `j` は表全体での左上の位置。どちらかの軸が空なら読み取らずに
  `initial` を返す。どの集計でも区切りの大きさには正の整数を渡す。
- `h5_block` は読み出した時点の値を持つ。`values` は行順の `array float` で、
  `na` と `nan` はブロック内の位置 `i*cols+j` を別々に記録する。
  その位置の 0 は計算に使わない。`h5_complete` は欠損があれば中止し、なければ
  [遅延行列](sources.md)を返す。`h5_masked` はどちらも[欠損](missing.md)として扱う。
- `h5_from_source` は数値行列から、`h5_from_masked` は欠損位置をすべて `NA` として
  ブロックを作る。区別を保つときは読み出したブロックをそのまま
  `h.write_h5_block i j block` に渡す。左上は行 `i`、列 `j`。
  `h.write_h5_rows i block` は列数が表と同じときに、`h.write_h5_cols j block`
  は行数が表と同じときに使う。
- 書き込み先は新規の表に限る。全セルを埋めた後、`save_h5` で保存し表を閉じる。
  `close_h5` は保存せずに閉じる。実行が終わると開いた表も閉じ、未保存の出力を破棄する。
  範囲外の読み書き、未記入の範囲の読み出し、既存のファイルへの保存などは実行を中止する。

### ファイルを用意せずに試す

[ホスト効果](../../lib/std/io/hdf5.yu)の `read` をハンドラで受ける。
次の例は上のビルドを行わずに試せる。左上から 2 行 3 列を 1 回読む例専用の応答である。

```yulang
use std::bioc::hdf5::*
use std::bioc::delayed::*
use std::bioc::missing::*

my sample (x:[hdf5] _) = catch x:
    hdf5::read (id,i,stop,j,end), resume -> resume ([2.0,0.0,4.0,0.0,6.0,8.0],[1],[3])
my source = h5_table {id:1,rows:2,cols:3}
my block = sample: source.read_h5_rows 0 2
say: (block.na,block.nan)
say block.h5_masked.row_nobs
say block.h5_masked.col_nobs
my values = h5_from_source [[2.0,4.0],[5.0,6.0]]
say values.h5_complete.row_sums
```

```text
([1], [3])
[2, 2]
[1, 1, 2]
[6.0, 11.0]
```

次の例では指定された長方形を 1 で埋めて返す。3 行 5 列の表を分割すると、
右端と下端でブロックが小さくなる。続いて、列ごとの分割で全要素を数える。

```yulang
use std::bioc::hdf5::*

my mock (x:[hdf5] _) = catch x:
    hdf5::read (id,i,stop,j,end), k ->
        my values = (0..<(stop-i)*(end-j)).map: \p -> 1.0
        mock (k (values,[],[]))
    v -> v
my table = h5_table {id:1,rows:3,cols:5}
my visit acc i j (block:h5_block) =
    acc+[(i,j,block.rows,block.cols)]
say: mock: table.fold_h5_tiles 2 3 [] visit
my count seen j block = seen + builtin::length block.values
say: mock: table.fold_h5_col_blocks 2 0 count
```

```text
[(0, 0, 2, 3), (0, 3, 2, 2), (2, 0, 1, 3), (2, 3, 1, 2)]
15
```

## HDF5 から主成分を求める

[`std::bioc::pcatools_hdf5`](../../lib/std/bioc/pcatools_hdf5.yu) では特徴量を行、
サンプルを列に置く。[実行例](hdf5/score_hdf5.yu)は最初に変動が小さい 1 行を除き、
訓練時に残した特徴量を ID で対応付けて、別の 2 地点の得点を保存する。
上の `hdf5` 付き CLI と変換コマンドを使う。

```sh
dir=$(mktemp -d)
yulang_matrix_hdf5 from-text examples/bioc/files/channels.csv "$dir/train.h5" \
    --dataset /measurements --hdf5array
yulang_matrix_hdf5 from-text examples/bioc/files/held_out.tsv "$dir/query.h5" \
    --dataset /measurements --hdf5array --tsv
"$cli" run examples/bioc/hdf5/score_hdf5.yu -- "$dir/train.h5" "$dir/query.h5" "$dir/scores.h5"
yulang_matrix_hdf5 to-text "$dir/scores.h5" - --hdf5array
```

- `pca_h5(rank=just 2,block_size=2,training)` は通常法で先頭 2 成分を求める。
  [CSV・TSV 版](files.md#特徴量が行のファイル)と同じ計算を使い、
  HDF5 の表を直接読み直す。中間の数値表を別ファイルにコピーしない。
  特徴量ごとの集計には 1 行を読み、分解には小さい方の軸の正方行列と
  `block_size` までの行または列のまとまりを使う。結果の得点と負荷量はメモリに残る。
- `random_h5_pca(k,training)` は[乱択法](randomized.md)。
  `annotated_h5_pca` と `annotated_random_h5_pca` は注釈の先頭列を ID として照合する。
  いずれも [PCAtools](pcatools.md) の `pca_result` を返す。
- `project_h5 future fit` は学習時の中心と尺度を使って予測する。行の順番は任意で、
  使わない行の値は読まない。必要な値に欠損があると中止する。
  開いた表は呼び出し側で `close_h5` を呼んで閉じる。
- `H5FeaturePCA` は `training.pca_h5`、`training.random_h5_pca k`、
  `fit.project_h5 future` を提供する。

### 注釈の順と表の順が違うとき

3 行 5 列の表をハンドラで用意する。読み出しが複数回あるため
[再開ごとに同じハンドラで包む](../../spec/05-effects.md)。
`block_size=2` の最後の区間は 1 列だけになる。

```yulang
use std::bioc::hdf5::*
use std::bioc::pcatools_hdf5::*
my mock (x:[hdf5] _) = catch x:
    hdf5::row_ids (id,i,j), k -> mock (k ["a","b","c"])
    hdf5::col_ids (id,i,j), k -> mock (k ["x","y","z","w","t"])
    hdf5::read (id,i,stop,j,end), k ->
        my a = [[1.0,2.0,3.0,4.0,5.0],[1.0,2.0,2.0,1.0,9.0],[2.0,-2.0,0.0,0.0,1.0]]
        my row = (j..<end).map: \p -> a[i][p]
        mock (k (row,[],[]))
    v -> v
my file = h5_table {id:1,rows:3,cols:5}
my f = [["id","units"],["c","u"],["b","v"],["a","u"]]
my s = [["id","day"],["t","5"],["z","3"],["x","1"],["w","4"],["y","2"]]
my fit = mock: annotated_h5_pca(block_size=2,rank=just 2,f,s,file)
my sampled = mock: annotated_random_h5_pca(oversample=0,iterations=3,1,f,s,file)
my held = mock: fit.project_h5 file
say: (fit.xvars,sampled.yvars)
say fit.feature_data
say sampled.metadata
say: (held.components,sampled.components)
say: fit.variance[0] > 79.8 and fit.variance[0] < 79.9
say: sampled.variance[0] > 79.8 and sampled.variance[0] < 79.9
```

```text
([a, b, c], [x, y, z, w, t])
[[id, units], [a, u], [b, v], [c, u]]
[[id, day], [x, 1], [y, 2], [z, 3], [w, 4], [t, 5]]
([PC1, PC2], [PC1])
true
true
```

## ID 付きの表

[5 個の測定器、4 地点の表](files/channels.csv)を R の HDF5Array の向きで保存し、
読み戻した表から[別の 2 地点](files/held_out.tsv)を予測する。
得点にも地点名と主成分名を付けて保存する。

```sh
cli=${CARGO_TARGET_DIR:-target}/release/yulang
dir=$(mktemp -d)
yulang_matrix_hdf5 from-text examples/bioc/files/channels.csv "$dir/train.h5" \
    --hdf5array --dataset /readings
yulang_matrix_hdf5 to-text "$dir/train.h5" "$dir/train.csv" \
    --hdf5array --dataset /readings --block-rows 2
"$cli" run examples/bioc/files/score_csv.yu -- \
    "$dir/train.csv" examples/bioc/files/held_out.tsv > "$dir/scores.csv"
yulang_matrix_hdf5 from-text "$dir/scores.csv" "$dir/scores.h5" --hdf5array
yulang_matrix_hdf5 to-text "$dir/scores.h5" - --hdf5array
```

### 読み出す向きと範囲

`to-text` は次の順に処理する。

1. `--dataset` で選んだ 2 次元の実数・整数のデータセットを開く。既定は `/matrix`。
   通常は h5py の第 0 軸が行、第 1 軸が列。
   [HDF5Array](https://www.bioconductor.org/packages/release/bioc/manuals/HDF5Array/man/HDF5Array.pdf#page=5)
   の `writeHDF5Array` が作った表には `--hdf5array` を付ける。
   [rhdf5 の配列の向き](https://bioconductor.org/packages/release/bioc/vignettes/rhdf5/inst/doc/rhdf5.html)
   に合わせて値の軸を逆にし、名前には R の行・列順を使う。
2. 行と列の名前は `--row-ids` と `--col-ids` で **転置前の論理軸** に対する
   1 次元 UTF-8 文字列のデータセットを指定する。省略した軸では
   [dimension scale](https://docs.h5py.org/en/stable/high/dims.html) が一つあれば使い、
   なければ元の位置を 0 始まりの文字列にする。複数ある場合は明示的に選ぶ。
3. `--transpose` で行と列を交換できる。`--rows START STOP` と `--cols START STOP` は
   **出力の向き** での 0 始まり、終端を含まない範囲。省略した軸は全体を取る。
4. [指定域を分割して読み](https://docs.h5py.org/en/stable/high/dataset.html#reading-writing-data)、
   左端が行 ID、先頭行が列 ID の CSV にする。`--tsv` を付けると TSV になる。

次は転置した後で先頭 2 地点と測定器 `level`、`change` を取り出す。

```sh
yulang_matrix_hdf5 to-text "$dir/train.h5" - --dataset /readings \
    --hdf5array --transpose --rows 0 2 --cols 1 3 --tsv
```

`from-text` は最初の欄を読み飛ばし、ID を
[UTF-8 の文字列](https://docs.h5py.org/en/stable/strings.html)で各軸に取り付ける。
`--dataset /matrix` なら `/.matrix_dimnames/1` と `/.matrix_dimnames/2` に置く。
両方向で `--block-rows` は一度に扱う行数、既定は 64。数値ブロックのほかに、
対象となる行と列の ID を保持する。0 行は扱えるが、少なくとも 1 列が必要。

- 各軸の ID は一意で空でないものに限る。NUL と欠測の ID は扱わない。
- 値は有限な binary64 に変換する。空欄や `NA` の補完はしない。
  HDF5 の整数や、符号と数字だけで書いたテキストの整数は、正確に表現できない場合に拒否する。
  小数点や指数付きの十進表記は binary64 に丸める。

## 欠損を含む密行列

既定では値が欠けていると変換を止める。密行列を変換するときに限り
`--allow-missing` を両方向に指定できる。下の例では読み出した CSV を
[Yulang の読み手](files.md)で確認し、欠損位置を保ったまま TSV へ書き出す。

```sh
yulang_matrix_hdf5 from-text examples/bioc/files/gaps.csv "$dir/gaps.h5" --allow-missing
yulang_matrix_hdf5 to-text "$dir/gaps.h5" "$dir/gaps.csv" --allow-missing
"$cli" run examples/bioc/files/masked_tsv.yu -- "$dir/gaps.csv" > "$dir/gaps.tsv"
yulang_matrix_hdf5 from-text "$dir/gaps.tsv" "$dir/gaps-r.h5" --allow-missing --hdf5array --tsv
```

- テキストからは、空欄と `NA` を浮動小数の NaN として保存する。
  文字列 `NaN`、無限大、壊れた数値は受け取らない。
- 読み出しでは、浮動小数の NaN と、`rhdf5-NA.OK` 属性が 1 の符号付き 32 ビット整数に
  記録された R の欠損値を空欄にする。R の `NA_real_` と `NaN` の区別は失われる。
  属性のない整数の最小値、観測した 0、負の 0 は数値として残る。
- ID の検査と無限大の拒否は変わらない。疎行列の省略された座標は数値の 0 で、
  Matrix Market との変換にはこのオプションを使わない。

### R の欠損値と NaN を区別する

区別を保つには、読み書きの両方で `--distinguish-missing` を選ぶ。
`--allow-missing` と同時には指定できない。次の表では `NA` と `NaN` は行名でもある。

```sh
printf ',x,y\nNA,NA,0.0\nNaN,NaN,-0.0\n' |
  yulang_matrix_hdf5 from-text - "$dir/types.h5" --hdf5array --distinguish-missing
yulang_matrix_hdf5 to-text "$dir/types.h5" - --hdf5array --distinguish-missing
```

```text
"","x","y"
"NA","NA",0.0
"NaN","NaN",-0.0
```

数値欄の空欄と `NA` は R の `NA_real_`、`NaN` は通常の NaN として書く。
読み出しでは、[R の判定](https://github.com/wch/r-source/blob/trunk/src/main/arithmetic.c)
に合わせ、NaN の下位 32 ビットが 1954 なら `NA` を出す。上で述べた属性付きの
欠損整数も `NA` になる。その他の NaN は `NaN` になり、個々のビット列は保存しない。
この区別を失った CSV や、観測の有無だけを持つ表から元の種類は復元できない。

### 距離が求まらない地点も保存する

先ほどの `gaps.csv` を基準に、[別の 4 地点](files/new_sites.tsv)を
[主成分の平面に射影する](files.md#欠損のある地点を主成分得点で照合する)。
距離を計算できない Hill の観測数は 0、距離は欠損のまま記録する。
読み戻すと観測数の列と距離の列を地点 ID とともに確認できる。

```sh
"$cli" run examples/bioc/files/nearest_sites.yu -- \
    "$dir/gaps.csv" examples/bioc/files/new_sites.tsv > "$dir/distances.csv"
yulang_matrix_hdf5 from-text "$dir/distances.csv" "$dir/distances.h5" --allow-missing --hdf5array
yulang_matrix_hdf5 to-text "$dir/distances.h5" - --allow-missing --hdf5array
```

## 圧縮した座標

行・列の ID は座標に含まれない。行列の位置と別表の対応は手元に残す。
[座標の例](files/sites.mtx)を Yulang で読み、重複をまとめてゼロを除いた後に変換する。

```sh
"$cli" run examples/bioc/files/normalize_mtx.yu -- \
    examples/bioc/files/sites.mtx > "$dir/ordered.mtx"
yulang_matrix_hdf5 from-mtx "$dir/ordered.mtx" "$dir/sparse.h5" --block-entries 2
yulang_matrix_hdf5 to-mtx "$dir/sparse.h5" "$dir/back.mtx" --block-entries 1
cmp "$dir/ordered.mtx" "$dir/back.mtx"
yulang_matrix_hdf5 to-mtx "$dir/sparse.h5" - --rows 0 3 --cols 1 4
```

- `from-mtx` は `print_mtx` が出す `coordinate real general` を受け取る。
  列順かつ列内は行番号の昇順で、同じ座標やゼロを含めない。その他の順序や対称形式は
  [normalize_mtx.yu](files/normalize_mtx.yu)で先に整える。
  `--group`（既定 `/matrix`）に `shape`、`indptr`、`indices`、`data` を持つ
  圧縮列（CSC）を作る。列ポインタの長さは列数 + 1。
- `to-mtx` は次の形式から保存順に書く。明示的なゼロや重複はそのまま残る場合がある。
  `--transpose`、`--rows`、`--cols` の順序は `to-text` と同じ。
  `--block-entries` は両方向で既定 4096。圧縮列で行の範囲を絞るとき、
  圧縮行（CSR）で列の範囲を絞るときは、先に対象の添字を読んで出力件数を数える。
  入力全体の検査には、範囲を絞らずに読み出す。

| グループ内で次元を示すもの | 圧縮方向 | `to-mtx` の向き |
| --- | --- | --- |
| `shape` データセット | CSC | `H5SparseMatrix` と同じ |
| [`shape` 属性、`encoding-version` が `0.1.0`](https://anndata.scverse.org/en/stable/fileformat-prose.html#sparse-array-specification-v0-1-0) | `encoding-type` が `csr_matrix` または `csc_matrix` | 属性の順 |
| [`h5sparse_shape` 属性](https://github.com/appier/h5sparse/blob/master/h5sparse/h5sparse.py) | `h5sparse_format` が `csr` または `csc` | 属性の順 |

[照合した HDF5Array 1.38.0](../../notes/verification/2026-12-23-bioc-exchange.md) では、
下の 2 形式を `H5SparseMatrix` に渡すと属性の順から転置された。
この R 側の向きに合わせる場合は `to-mtx` に `--transpose` を付ける。
扱う単位は一つの数値行列で、同じファイル内の他のオブジェクトは変換しない。

### 疎行列のグループを直接読む

ネイティブ版の `open_h5(dataset="/matrix",path)` には上の 3 形式のグループも指定できる。
[2 行 3 列ずつ非ゼロ数と総和を求める例](hdf5/count_tiles.yu)を、上で作成したファイルで実行する。

```sh
"$cli" run examples/bioc/hdf5/count_tiles.yu -- "$dir/sparse.h5"
```

```text
(5, 7, (8, 19.0))
```

- `hdf5array=false` では `shape` または `h5sparse_shape` の順に読み取る。
  `hdf5array=true` は `H5SparseMatrix` と同じ向きで、`shape` がデータセットの
  場合はそのまま、属性に寸法を持つ場合は転置する。軸の ID は 0 から始まる位置を文字列にしたもの。
- 表を開くときにポインタと添字を一度検査する。同じ座標が複数回あれば、
  値がゼロでも欠損でも中止する。添字の順序だけが異なる表は読める。
  重複を足し合わせる場合は `to-mtx` で明示的な座標を取り出し、上の手順でまとめる。
- 読み取った範囲を密な `h5_block` にする。省略されたセルは観測された 0、
  明示的な `NA` と `NaN` は欠損位置として得られる。全体を手元に置けない表には
  `fold_h5_tiles` を使う。圧縮方向と直交する薄い切り出しを繰り返すと添字を何度も読むので、
  可能なら CSC を列のまとまり、CSR を行のまとまりで読む。
- 疎行列のグループは読み取り専用。`create_h5` は密行列を作る。圧縮列の出力には `from-mtx` を使う。

## R から結果を読む

上で `--hdf5array` を付けて保存した得点と欠損を含む表、`from-mtx` で作った圧縮列を読み出す。
R に HDF5Array と Matrix が入っている環境で実行する。

```sh
Rscript --vanilla - "$dir" <<'RS'
suppressPackageStartupMessages(library(HDF5Array))
incoming <- read.delim("examples/bioc/files/new_sites.tsv", row.names=1,
                       check.names=FALSE, na.strings=c("", "NA"))
setwd(commandArgs(trailingOnly = TRUE)[1])
scores <- as.matrix(HDF5Array("scores.h5", "matrix"))
stopifnot(identical(rownames(scores), c("coast", "plain")),
          identical(colnames(scores), c("PC1", "PC2")))
gaps <- as.matrix(HDF5Array("gaps-r.h5", "matrix"))
stopifnot(identical(rownames(gaps), c("North", "West", "South", "East")),
          identical(colnames(gaps), c("x", "y", "z")),
          identical(unname(rowSums(!is.na(gaps))), c(2, 1, 0, 3)),
          gaps["North", "x"] == 0, gaps["West", "y"] == 0)
training <- gaps[rowSums(!is.na(gaps)) > 0, ]
q <- as.matrix(incoming[, colnames(training)])
observed <- rowSums(!is.na(q))
for (j in seq_len(ncol(training))) {
    m <- mean(training[, j], na.rm=TRUE)
    training[is.na(training[, j]), j] <- m
    q[is.na(q[, j]), j] <- m
}
fit <- prcomp(training, rank.=2)
d <- apply(predict(fit, q), 1, function(point) {
    min(sqrt(rowSums(sweep(fit$x, 2, point)^2)))
})
d[observed == 0] <- NA_real_
distances <- as.matrix(HDF5Array("distances.h5", "matrix"))
stopifnot(identical(rownames(distances), rownames(q)),
          identical(colnames(distances), c("observed", "distance")),
          all(distances[, "observed"] == observed),
          isTRUE(all.equal(distances[, "distance"], d, tolerance=1e-12)))
sparse <- as.matrix(H5SparseMatrix("sparse.h5", "/matrix"))
stopifnot(identical(sparse, as.matrix(Matrix::readMM("ordered.mtx"))))
print(scores)
RS
```
