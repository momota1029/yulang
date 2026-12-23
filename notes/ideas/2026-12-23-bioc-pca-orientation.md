# 行と列のどちらを観測として扱うか

Status は相談用。以下は既存の関数、メソッド、role を使った例で、仕様変更の決定はない。

## 両方とも型が通る例

測定項目が 2 行、地点が 4 列のデータを考える。各組の先頭に得点の行数、
次に第 1 主成分の寄与率を百分率で表示する。

```yulang
use std::bioc::delayed::*
use std::bioc::singular::*
use std::bioc::pcatools::*

my m = delayed_rows [[-1.0,1.0,0.0,0.0],[0.0,0.0,-2.0,2.0]]
my by_site = m.pca_source
my by_row = m.run_pca
my same_sites = m.delayed_transpose.run_pca
say: (builtin::length by_site.rotated, by_site.variance[0])
say: (builtin::length by_row.x, by_row.variance[0])
say: (builtin::length same_sites.x, same_sites.variance[0])
```

```text
(4, 80.0)
(2, 100.0)
(4, 80.0)
```

- [`pca_source`](../../examples/bioc/pcatools.md) は列を観測とする。4 地点を比べる。
- [`run_pca`](../../examples/bioc/decomposition.md) は行を観測とする。この入力のままなら 2 項目を比べる。
  2 個の観測を中心化すると、変動する方向は高々 1 個になる。
- `delayed_transpose` を通すと、`run_pca` でも 4 地点を比べられる。

## 相談したいこと

どちらも `MatrixSource` を受け取る。行数と列数が同じ行列でも軸の意味は変わらないため、
次元だけを手がかりに向きを選ぶことはできない。

まずは行・列の見出しを持つ [`experiment_view`](../../examples/bioc/views.md) と
`assay_pca` で意図を表せるかを見る。見出しを持たない行列でも区別したい場合には、
軸の向きを表す関数名を使う案と、向きの情報を持つ型を介してメソッドを選ぶ案がある。
どの段階で意味を指定するのが読みやすいか、転置や列選択を重ねた例で比べたい。
記法を検討するなら、[列の選択とモデル式の例](2026-12-23-statistical-expressions.md)も一緒に見る。
