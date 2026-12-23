# 少数の主成分や特異値を求める

[実行例](randomized.yu)は 8 地点の測定から 2 成分を求める。
成分数が行数・列数のどちらよりも十分小さく、近似を許せるときに使う。
既存の [`run_pca` や `run_svd`](decomposition.md) は従来どおり QR 法で計算する。

```yulang
use std::bioc::sparse::*
use std::bioc::singular::*
use std::bioc::randomized::*

my m = sparse_matrix 8 4 [0,1,3,7,3,1] [0,1,2,3,1,2] [6.0,5.0,3.0,0.3,3.0,-2.0]
my p = run_random_pca(oversample=1,iterations=1,seed=42,2,m)
say p.variance
say: p.predict_rows (sparsify [[6.0,0.0,0.0,0.0]])
```

寄与率は約 50.188% と 32.082%。分母は前処理後の行列全体の二乗和で、残りの成分も含める。
空の 4 行も 1 行ずつ観測として数える。予測に与えた行は元の第 0 行と同じなので、
得点は `p.x[0]` と丸めの範囲で一致する。

## 関数と向き

`k` は欲しい成分数で、1 から行数・列数の小さい方までの整数を渡す。
`std::bioc::randomized` の `RandomDecompositions` は表の先頭 3 行のメソッドを提供する。
下の 3 行は `std::bioc::pcatools` を開いて使う。

| 関数 | 既定値でのメソッド | 入力の向きと結果 |
| --- | --- | --- |
| `run_random_svd(k,m)` | `m.run_random_svd k` | 任意の行列から `svd_result`。左右のベクトルは `u`、`v`、特異値は `d` |
| `random_singular_values(k,m)` | `m.random_singular_values k` | 任意の行列から降順の `array float`。最終的なベクトルの回収を省く |
| `run_random_pca(k,m)` | `m.run_random_pca k` | 観測 × 変数から `pca_decomposition`。2 観測以上が必要 |
| `random_pca_source(k,m)` | `m.random_pca_source k` | 特徴量 × サンプルから [`pca_result`](pcatools.md)。`transposed=true` で逆向きにできる |
| `annotated_random_pca(k,rows,cols,m)` | 関数のみ | 特徴量 × サンプルと注釈から `pca_result` |
| `random_assay_pca(k,index,e)` | `e.random_assay_pca k index` | 実験の第 `index` 測定行列から `pca_result`。位置は 0 始まり |

CSV や TSV から直接学習する場合は、[特徴量ファイルの近似法](files.md#特徴量ファイルで先頭の数成分を近似する)を参照。

表の `m` に[疎行列](sparse.md)、[遅延行列](sources.md)、自作の `MatrixSource` を渡せる。
通常の行リストは `delayed_rows`、二重配列は `delayed_array` で包む。
圧縮列から直接計算するときは、`compressed_matrix` をそのまま渡す。

## 精度と計算量

- `center` の既定は SVD では `false`、PCA では `true`。`scale` はいずれも `false`。
  PCAtools 形式の 3 関数では `remove_var` で特徴量を絞った後に成分数の上限が決まる。
- `oversample=5` は探索する方向を `k` より 5 本多く取る指定。`iterations=2` は
  基底を改善する反復回数。両方とも 0 以上の整数で、反復法では 0 でも最初の無作為抽出を行う。
  幅が短い軸を覆うときは QR 法の通常の分解を使う。
- `seed=1` は [乱数](../stats/README.md)の初期値で、1 から 2147483646 の範囲を使う。
  同じ入力形式と設定で再現できる。R の乱数列とは異なる。
  疎行列の行数が格納数を超えるときは、空行をまとめた座標で抽出する。
  同じ値を持つ遅延行列とは、同じ種でも別の近似になり得る。
- 特異値が近い場合は `oversample` や `iterations` を増やし、種を変えて寄与率や
  復元誤差を比較する。重複した特異値の近くでは成分の符号や向きも変わり得る。
  近似誤差の上限を指定したり、自動的に収束まで反復したりする機能はない。
- 探索幅を `b`、反復回数を `t` とすると、変換後の行列と転置に対してそれぞれ
  `b(t+1)` 回の[ベクトル積](sources.md)を使う。遅延行列は積のたびに読み出す。
  ほかに変換の決定、PCA の全二乗和、特徴量の絞り込みにも読み出しが必要になる。
  保持する基底と射影は行数と列数の和に `b` を掛けた規模で、最後の QR と Jacobi 回転の
  正方行列は一辺が `b`。得点や特異ベクトルは元の位置に戻した密な配列になる。

[BiocSingular の分解](https://bioconductor.org/packages/release/bioc/vignettes/BiocSingular/inst/doc/decomposition.html)と
[部分空間反復の論文](https://arxiv.org/abs/0909.4061)を参照した。
[照合記録](../../notes/verification/2026-12-23-sparse-decompositions.md)に、NumPy の QR・SVD を使った独立計算、復元誤差と 144 行 48 列の疎行列での速度比較を記した。
