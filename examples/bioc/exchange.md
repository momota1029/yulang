# 数値行列を少しずつ出力する

[一つ上の一覧](README.md)から使う行列を選び、表なら `std::bioc::exchange`、
座標なら `std::bioc::matrix_market` を開く。どちらも標準ライブラリだけで使える。
大きな表をファイルへ送るには、ネイティブ版の標準出力をファイルに向ける。

## ID を付けた CSV と TSV

```yulang
use std::bioc::delayed::*
use std::bioc::exchange::*

my a: array (array float) = [[1,2],[3,4],[5,6]]
my rows = ["level","gain,2","rate\u{22}B"]
my places = ["north","港"]
print_csv(block_size=2,rows,places,delayed_array a)
```

```text
,"north","港"
"level",1.0,2.0
"gain,2",3.0,4.0
"rate""B",5.0,6.0
```

- `print_csv(rows,cols,m)` と `print_tsv(rows,cols,m)` の既定は 64 行ずつ。
  `block_size` は正の整数で、行 ID に含まれる改行は行数に数えない。
- `m` は [MatrixSource](sources.md) を実装した値。配列は `delayed_array`、
  リストは `delayed_rows` で包む。疎行列を渡すと、ゼロの位置も含めて全要素を読む。
- 行・列の ID はそれぞれ長さが次元と一致する `list str`。空文字や同じ軸内の重複はエラー。
  先頭の欄は空け、各 ID を二重引用符で囲む。ID 中の二重引用符は二つ重ねる。
  0 行なら見出しだけを出力する。0 列には対応しない。
- 数値は有限な `float`。長い十進表記は指数を使って短くし、読み戻したときに同じ
  binary64 の値になるようにする。疎行列では符号付きゼロも省略される。

### 加工後の測定表を出す

`summarized_experiment` で行や列を選んだあとは、出力する表と ID を同じ値から取り出す。
この例では行の順を変え、サンプル C と A をこの順で残す。

```yulang
use std::bioc::*
use std::bioc::delayed::*
use std::bioc::exchange::*

my x = summarized ["level","gain"] ["A","B","C"] [[2,4,8],[3,5,7]]
my e = x.subset_ids ["gain","level"] ["C","A"]
print_csv(e.row_ids,e.col_ids,delayed_array (e.assay_array_at 0))
```

```text
,"C","A"
"gain",7.0,3.0
"level",8.0,2.0
```

`assay_array_at 0` は先頭の測定表を選ぶ。別の測定表は番号を変えて取り出す。
CSV の先頭列は行 ID、先頭行は列 ID になる。ほかの注釈列、別の測定表、
処理の設定は含まれない。元の注釈と合わせる際は ID を使う。

### ネイティブ版で保存先を指定する

小さい表なら、上の例の最後の `print_csv` を次の処理に替えると、保存先を引数で渡せる。
`yulang run write_csv.yu -- result.csv` のように実行する。例では既存のパスを断る。

```yu
my target = case args::get():
    [file] -> std::text::path::of_bytes: std::text::str::to_bytes file
    _ -> builtin::abort "expected one new CSV path"
if std::io::file::exists target: builtin::abort "output path already exists"

my table = delayed_array (e.assay_array_at 0)
my collect chunks text = chunks+[text]
my parts = table.fold_csv_chunks 64 [] collect e.row_ids e.col_ids
std::io::file::write_text target (parts.join "")
```

`write_text` はファイル全体を書き換える。断片ごとに呼んでも追記はできない。
この例は出力全体をメモリに置くため、大きい表なら `print_csv` と
[標準出力の転送](#ファイルに保存する)を使う。

### 自分の処理に渡す

`MatrixText` の `m.fold_csv_chunks size z send rows cols` は、
`send 状態 文字列` を見出しに 1 回、その後は最大 `size` 行ごとに 1 回適用する。
次は 3 行を 2 行ずつ処理し、見出しを含めて呼び出し回数を数える例。

```yulang
use std::bioc::delayed::*
use std::bioc::exchange::*

my m = delayed_rows [[7.0],[8.0],[9.0]]
my ids = ["a","b\nc","d"]
my count n text = n+1
say: m.fold_csv_chunks 2 0 count ids ["level"]
say: fold_tsv_chunks 1 0 count ids ["level"] m
```

```text
3
4
```

`m.fold_tsv_chunks` も同じ引数順。関数形は `fold_csv_chunks size z send rows cols m` と
`fold_tsv_chunks size z send rows cols m`。戻り値は最後の状態。各文字列は LF で終わる。
状態に全断片を保存すると、出力全体に相当する領域が要る。

## Matrix Market の座標

`print_mtx(m)` は圧縮列から非ゼロ値だけを列順に出力する。先頭の断片には形式と
次元・記録数の 2 行を入れ、その後の断片には既定で最大 512 座標を入れる。
列の途中で区切ることもある。`MatrixMarket` の `m.fold_mtx_chunks size z send`、
関数形の `fold_mtx_chunks size z send m` でも断片を受け取れる。

```yulang
use std::bioc::sparse::*
use std::bioc::matrix_market::*

my m = sparse_matrix 4 3 [2,1,2,3] [0,2,0,2] [5.0,-2.0,2.0,1.5]
my keep xs text = xs+[text]
my chunks = m.fold_mtx_chunks 2 [] keep
say: builtin::length chunks
say: (chunks.join "") == m.matrix_market
print_mtx(block_size=2,m)
```

```text
3
true
%%MatrixMarket matrix coordinate real general
4 3 3
3 1 7.0
2 3 -2.0
4 3 1.5
```

`matrix_market m`、`m.matrix_market`、`write_mtx path m` は全体を一つの文字列にする。
読み出す座標を選ぶ場合は [部分行列の読込み](sparse.md#行と列を指定して読み込む)を参照。

## ファイルに保存する

[疎行列を CSV にする例](exchange.yu)、[別の地点の主成分得点を出す例](files/score_csv.yu)、
[座標の重複をまとめる例](files/normalize_mtx.yu)をリポジトリのルートから実行する。
`score_csv.yu` は[学習用の CSV と予測用の TSV](files.md#特徴量が行のファイル)を受け取る。
予測する列が出力の行、選んだ主成分が出力の列になる。

```sh
cli=${CARGO_TARGET_DIR:-target}/release/yulang
dir=$(mktemp -d)
"$cli" run examples/bioc/exchange.yu > "$dir/places.csv"
"$cli" run examples/bioc/files/score_csv.yu -- \
    examples/bioc/files/channels.csv examples/bioc/files/held_out.tsv > "$dir/scores.csv"
"$cli" run examples/bioc/files/normalize_mtx.yu -- \
    examples/bioc/files/sites.mtx > "$dir/ordered.mtx"
```

途中でエラーになっても、それまでの出力は残る。既存のファイルを更新する場合は別の場所に出力し、
正常終了を確認してから差し替える。`write_mtx` を同じパスに繰り返しても追記にはならない。

### 主成分得点と地図の座標を一緒に保存する

[地図を出力する例](files/map_csv.yu)は特徴量が行、サンプルが列の
[CSV](files/channels.csv) を受け取る。先頭列は特徴量 ID。
主成分得点の上位 2 軸を [UMAP](umap.md) に渡し、1 サンプルを 1 行にして出力する。

```sh
dir=$(mktemp -d)
yulang run examples/bioc/files/map_csv.yu -- examples/bioc/files/channels.csv > "$dir/map.csv"
```

出力の先頭は `,"PC1","PC2","UMAP1","UMAP2"`。行 ID は入力の列名を順に使い、
この例では `north`、`south`、`east`、`west` になる。`delayed` に各列の読み方を渡すと、
4 列の表をもう一枚作らずに書き出せる。計算した得点と地図の座標はメモリに置く。
入力には 2 軸を求められる数値表を使う。近傍数は自分を含めて 3、乱数の種は 25、
更新は 80 エポックとした。これらは入出力を試すための設定である。

## 欠損と観測された 0 を別々に保存する

`std::bioc::masked_files` の `MaskedText` は、観測済みの 0 を `0.0` と書き、
未観測の位置は空欄にする。欠損位置では元の値を読まない。
次の例は 2 行目が丸ごと欠損した表を出力する。

```yulang
use std::bioc::masked_files::*
use std::bioc::missing::*
use std::bioc::delayed::*

my a = delayed 2 2: \i j ->
    if i == 0 and j == 1: 0.0 else: builtin::abort "read a missing value"
my m = a.with_presence [[false,true],[false,false]]
my send acc chunk = acc+chunk
my csv = m.fold_masked_csv_chunks 1 "" send ["A","B"] ["x","y"]
print csv
```

```text
,"x","y"
"A",,0.0
"B",,
```

`fold_masked_tsv_chunks` はタブ区切りで同じ順に渡す。
標準出力には `print_masked_csv(block_size=64,rows,cols,m)` または
`print_masked_tsv(block_size=64,rows,cols,m)` を使う。
[変換例](files/masked_tsv.yu)は [CSV を読み](files.md)、行名と列名を保って TSV に変換する。

[HDF5 との変換](hdf5.md)には Rust 製の `yu-hdf5` と Python の補助ツールが使える。
