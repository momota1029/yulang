# 正負の固有値を持つ行列と特異な行列

[正定値行列の計算](cox.md) ・ [統計ガイド](README.md)

## 実対称行列を分解する　`std::stats::spectral`

```yulang
use std::stats::spectral::*
use std::stats::methods::*

my x = [[1.0,2.0],[2.0,1.0]]
my e = x.symmetric_eigen
say e.values
say e.axes
say e.reconstruct_symmetric
my positive_part v = if v > 0.0: v else: 0.0
say: e.eigen_transform positive_part
say: e.eigen_solve 0.0 [1.0,-1.0]

my a = [[1.0,1.0],[1.0,1.0]]
my s = symmetric_eigen a
say: s.eigen_rank 1.0e-12
say: s.eigen_solve 1.0e-12 [1.0,3.0]
```

最初の行列の固有値は 3 と −1。負の固有値を 0 にして組み立て直すと、全要素が
1.5 の半正定値行列になる。元の行列で右辺を `[1,-1]` とした解は `[-1,1]`。
二つ目の行列の階数は 1 で、右辺 `[1,3]` は列空間に入らない。
残差の二乗和を最小にする解のうち長さが最小のものは `[1,1]` になる。

- `symmetric_eigen rows` に有限値からなる空でない正方行列を渡す。
  対応する上三角と下三角は等しい必要がある。固有値だけが要る場合は
  `symmetric_eigenvalues rows` で固有ベクトルの保持と更新を省ける。
- 結果の `eigen_system` の `values` は固有値の降順。`axes[h]` は
  `values[h]` に対応する単位固有ベクトル **1 本を 1 行** に並べたもの。
  絶対値が最大の成分のうち最初の成分が正になるようにする。
  同じ固有値の軸は一意に決まらない。`sweeps` は Jacobi 法で回転を行った周回数。
- `reconstruct_symmetric fit` は元の行列を再構成する。
  `eigen_transform f fit` は各固有値に一度ずつ `f` を適用してから同じ軸で組み立て直す。
  入力と出力は両方とも実数で、変換後も有限な値が必要になる。
- `eigen_rank tolerance fit` と `eigen_solve tolerance b fit` は固有値の絶対値が
  最大絶対値の `tolerance` 倍を超える軸を使う。前者はその本数を返す。
  後者は右辺 `b` を各軸に射影し、対応する固有値で割って解を作る。
  除いた軸の係数は 0。小さな丸め誤差を残したくないときは、正の相対許容値を選ぶ。

対称行列の上三角を保持し、全ての軸の組を順に処理する。
必要な領域は一辺の二乗に比例する。100 周内に停止条件を満たさない場合は中止する。
[検査記録](../../notes/verification/2026-12-27-bioc-clusters.md)に
R の [eigen](https://stat.ethz.ch/R-manual/R-devel/library/base/html/eigen.html) との比較を載せた。
