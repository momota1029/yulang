# 行列を分割して SVD と PCA を計算する

[実行例](decomposition.yu)は、別の地点で測った値を学習時の軸に射影する。
入力には [疎行列](sparse.md)、[遅延行列](sources.md)、自作の `MatrixSource` を使える。
`delayed_array a` は `array (array float)` を読み出し元にし、`delayed_rows rows` は
通常の行リストから添字アクセス用の配列を作る。

| 使う関数 | 行 × 列 | 返り値 |
| --- | --- | --- |
| `run_svd` | 任意 | `svd_result`。左特異ベクトル `u`、特異値 `d`、右特異ベクトル `v` |
| `singular_values` | 任意 | 降順の特異値だけを `array float` で返す |
| `run_pca` | 観測 × 変数 | `pca_decomposition`。得点 `x`、負荷量 `rotation`、標準偏差 `sdev` など |
| `pca_source`、`annotated_pca` | 特徴量 × サンプル | [PCAtools 形式](pcatools.md)の `pca_result`。得点 `rotated`、負荷量 `loadings`、注釈など |

## 特異値と左右のベクトル

[BiocSingular の分解](https://bioconductor.org/packages/release/bioc/vignettes/BiocSingular/inst/doc/decomposition.html)
のように、先頭の成分数を指定できる。`std::bioc::singular` の `MatrixDecompositions` は、
既定値で使う `m.run_svd`、`m.singular_values`、`m.run_pca` を提供する。

```yulang
use std::bioc::sparse::*
use std::bioc::singular::*

my m = sparse_matrix 3 2 [0,1] [0,1] [3.0,4.0]
say m.singular_values
my fit = run_svd(rank=just 1,block_size=2,m)
say fit.d
say fit.reconstruct
```

```text
[4.0, 3.0]
[4.0]
[[0.0, 0.0], [0.0, 4.0], [0.0, 0.0]]
```

`reconstruct_svd fit` または `fit.reconstruct` で、選んだ成分の積
`u diag(d) vᵀ` を計算する。`u` と `v` は 1 列が 1 成分。中心化と尺度の調整を指定した場合、
復元されるのは調整後の行列。全要素がゼロなら `d` はゼロで、座標軸を基底に使う。
同じ特異値に属する軸の向きは一意に決まらない。

## PCA の得点と新しい観測の射影

```yulang
use std::bioc::delayed::*
use std::bioc::sparse::*
use std::bioc::singular::*

my obs = sparse_matrix 4 2 [0,1,2,3] [0,0,1,1] [-1.0,1.0,-2.0,2.0]
my p = run_pca(rank=just 1,block_size=3,obs)
say p.variance
say: p.predict_rows (delayed_rows [[3.0,5.0],[0.0,-1.0]])
```

```text
[80.0]
[[5.0], [-1.0]]
```

`p.variance` は全成分の分散和を分母とした百分率。`p.sdev` は特異値を
√(観測数 − 1) で割った値。`project_pca_rows p source` または `p.predict_rows source` は
学習時の[変換](sources.md) `p.transform` を再利用する。列は学習時と同じ順に並べる。
疎行列の予測には[中心と尺度を適用した積](sources.md)を使う。

## 分割幅と保持するデータ

- `rank=just k` で返す列数を指定する。行数と列数の小さい方を `q` とすると、
  `1 ≤ k ≤ q`。省略時は `q`。行と列はどちらも 1 以上、PCA は観測が 2 行以上必要になる。
- `center` は SVD で既定が `false`、PCA で `true`。`scale` はどちらも既定が `false`。
  変換後のすべての値がゼロなら PCA の寄与率は定義できない。
- `block_size` は正の整数で既定値は 64。QR 更新では長い方の軸をこの幅で分けて読み、
  `q × q` の三角行列を更新する。最後にこの小さい行列を Jacobi 法で分解する。
  短い軸の長さ `q` に対して二次の作業領域を使う。小さい `rank` を指定してもここは変わらない。
- 遅延行列で中心化と尺度調整を両方省いた SVD は、最初の走査で最大絶対値だけを保持する。
  中心化や尺度調整を指定した場合は 1 列ずつ変換係数を求める。
  QR 更新は 1 ブロックずつ、得点やベクトルの回収は 1 行ずつ読み出す。
  `singular_values` は回収のための走査を省く。繰り返し同じ値が読める入力を使う。
- 左右のベクトルや得点は密な配列に保存する。全成分の出力や `fit.reconstruct` は
  元の行列と同じ大きさになり得る。少数の成分だけを近似する場合は[部分空間反復](randomized.md)を使える。

## 空の行や列が多いとき

`compressed_matrix` を直接渡すと、格納した値と暗黙のゼロの個数から変換を決める。
空列は取り除き、空行は中心化しないときだけ取り除く。中心化すると、元は空だった各行が
同じベクトルになる。これらを 1 行にまとめ、空行の本数の平方根を掛けてから QR に渡す。
最後に得点と負荷量を元の順で戻し、必要ならゼロの特異値と直交するベクトルを補う。
`scale=true` のときは空列を含む定数列があるとエラーになる。

三角行列の一辺は、こうして縮めた行数と列数の小さい方になる。残った範囲ではゼロの位置も読むので、
すべての行と列に値があれば縮まらない。`singular_values` は元の行数分の出力を必要としない。
`as_delayed` で包んだ後は、一般の読み出し関数と同じ計算になる。特異ベクトルの符号や
重複した特異値に対応する基底は計算順で変わり得る。
