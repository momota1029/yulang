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
[HDF5 との変換](hdf5.md)には Rust 製の `yu-hdf5` と Python の補助ツールが使える。
