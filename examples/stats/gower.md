# 種類の違う列で施設を比べる

[型付きの表](dataframe.md) ・ [代表点を選ぶ](medoids.md) ・ [統計ガイド](README.md)

施設の規模、立地、夜間の利用可否を一緒に比べ、代表的な施設を二つ選ぶ。
施設名は結果を読むときだけ使う。列の場所は 0 から数える。

## 比べる列を選ぶ　`std::stats::gower`

```yulang
use std::stats::dataframe::*
use std::stats::gower::*
use std::stats::methods::*

my d = dataframe [
    str_column "施設" ["丘","森","橋","川"],
    int_column "席数" [20,30,90,100],
    str_column "立地" ["山","山","市街","市街"],
    bool_column "夜間" [false,false,true,true]]
my s = d.gower_at [1,2,3]
my p = s.gower_details 0 1
say p.columns
say p.differences
say p.shares
say p.distance
my fit = s.pam_distances 2
say fit.labels
say: fit.medoid_values (d.strings 0).values
say: s.linkage_average.cut 2
```

「丘」と「森」の席数の差は 10 席。表全体の幅 80 席で割ると 0.125 になる。
立地は同じなので差は 0。夜間は両方とも利用できず、この例では比較から外れる。
残る 2 列で平均した距離は 0.0625。PAM でも平均連結法でも最初の二つと最後の二つに分かれ、
PAM は「森」と「橋」を選ぶ。

- `gower d` は全列を使う。`gower_at ids d` は選択した列で整数・実数を量、
  文字列を同じかどうかだけを見る分類、真偽値を非対称な二値として扱う。
- `gower_by terms d` は列ごとに比較方法を指定する。`gower_term` の列番号は重複できない。
  `gower_weight w t` で相対的な重みを指定する。省略時は 1。有限の非負値を使い、
  少なくとも一つは正にする。
- 関数のほか、`use std::stats::methods::*` で表の `.gower`、`.gower_at`、
  `.gower_by` が使える。結果の `gower_space` は `Dissimilarity` を満たし、
  [分割や階層化](clustering.md)に渡せる。準備済みの `gower_axis` が列の型、範囲、
  マスクを保持する。準備時に行数の二乗の領域を確保しない。
  同じ距離を `s.pcoa 2` で[主座標分析](ordination.md)に使える。

| 比較方法 | 有効な列 | 各列での差 |
| --- | --- | --- |
| `gower_numeric j` | 整数・実数 | 絶対差を観測値の範囲で割る。定数列は 0 |
| `gower_nominal j` | すべて | 同じなら 0、違えば 1 |
| `gower_ordered j levels` | 文字列 | 指定した水準の位置で数値列と同じ計算。使っていない中間の水準も数える |
| `gower_rank j` | 整数・実数 | 観測した異なる値に小さい順で連番を付けてから数値列と同じ計算 |
| `gower_logratio j` | 正の整数・正の実数 | 2 値の対数の差の絶対値を、対数の観測範囲で割る |
| `gower_symmetric j` | 真偽値・0 と 1 | 両方偽でも一致と数える |
| `gower_asymmetric j` | 真偽値・0 と 1 | 両方偽なら列を外す。両方真なら 0、ほかは 1 |

## 水準を指定し、列の重みを変える

```yulang
use std::stats::dataframe::*
use std::stats::gower::*

my d = dataframe [
    str_column "等級" ["小","中","特大"],
    int_column "料金" [100,200,400],
    int_column "利用数" [3,3,19],
    opt_bool_column "夜間" [just false,just false,nil]]
my size = gower_ordered 0 ["小","中","大","特大"]
my s = gower_by [size,gower_logratio 1,gower_rank 2,
    (gower_symmetric 3).gower_weight 3.0] d
say: (s.gower_details 0 1).differences
say: (s.gower_details 0 1).shares
say: s.gower_pair 0 2
my nights = gower_at [3] d
say nights.gower_matrix
```

先頭の 2 行で、等級の差は 1/3、料金の差は 1/2、利用数と夜間の差は 0。
夜間は対称な二値として重みを 3 にしたので、全体の半分を占める。
夜間だけを既定の非対称な二値で比べた `nights` では、異なるどの 2 行にも距離が付かない。

## 比較できなかった組を調べる

`gower_pair i j s` は `opt float` を返す。片方でも欠損の列、重み 0 の列、
非対称な二値で両方偽の列を外してから、残りの列で重み付き平均を取る。
異なる 2 行で比較できる列が 0 個なら `nil`。対角は常に `just 0.0`。

`gower_details i j s` の `distance` は同じ答え。`columns` は元の列番号、
`differences` は各列の差（除外時は `nil`）、`shares` は再配分した重み
（除外時は 0）、`count` は計算に入った列数である。

`gower_condensed s` は上三角を行順に、`gower_matrix s` は対称な行列で返す。
どちらも `nil` を残す。数値を必要とする `distance` やクラスタリングで比較不能な組を
読み出すと、その 2 行の位置を添えて中止する。比べる列が組ごとに変わるため、
この非類似度が三角不等式を満たすとは限らない。

[R の daisy](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/daisy.html)
との[照合例](../../notes/verification/2026-12-27-bioc-clusters.md)も参照。
