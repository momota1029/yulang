# 群数を変えてまとまり方を比べる

[階層クラスタ](clustering.md) ・ [代表点](medoids.md) ・ [分割の安定性](../bioc/stability.md) ・ [統計ガイド](README.md)

9 地点を Ward 法で分ける。1 群から順に群数を増やすと、同じ群の点どうしの距離は
小さくなる。比較用に作った一様乱数の表でも同じことが起こる。
Gap 統計量は、各群数で比較用の表と観測した表のばらつきを対数の差で表す。

## どの群数で差が広がるか　`std::stats::gap`

```yulang
use std::stats::methods::*
use std::stats::gap::*

my x = [[1.0,2.0],[1.4,1.8],[0.9,2.3],
        [7.1,2.0],[7.0,2.4],[6.6,1.8],
        [4.2,7.7],[3.8,8.1],[4.0,8.4]]
my split k rows = rows.hclust_ward.cut k
my fit = x.gap_statistic 42 12 2 5 split
say fit.gaps
say fit.errors
say fit.selected.first_se
say fit.selected.tibshirani
say: split fit.selected.first_se x
say: (fit.gap_choice 0.5).global_se
```

`x.gap_statistic 42 12 2 5 split` は、種 42 から 12 回標本を作り、
距離の 2 乗を使って最大 5 群までを調べる。この短い例では次の値を得る。

| 群数 | Gap | シミュレーション誤差 |
| ---: | ---: | ---: |
| 1 | −0.902 | 0.304 |
| 2 | −0.744 | 0.421 |
| 3 | 2.548 | 0.443 |
| 4 | 2.203 | 0.493 |
| 5 | 2.010 | 0.618 |

最初の山は 3 群で、山の高さからその誤差を引いた 2.105 以上になるのも
3 群が最初である。`first_se` は 3 を返し、分割は `[0,0,0,1,1,1,2,2,2]` になる。

一方、隣だけを比べる `tibshirani` は 1 を返す。1 群から 2 群への改善幅 0.159 は、
2 群の誤差 0.421 以内なので、3 群まで進む前に条件を満たす。
山の位置とその前後の値も確認したい。同じ種なら同じ標本を使える。標本数を増やして
結果の変わり方も調べられる。

[週末の利用者数](../yumark_statistics/README.md#比べる相手で群数はどう変わるか)では、
`std::mark::clusters` の `gap_reference_plot` で二通りの標本を比べる。
`fit.gap_plot` は各候補の値と誤差を描き、`first_se` を強調する。
`fit.gap_plot_at fit.selected.tibshirani` のように、別の規則で選んだ群数を指定できる。

### 群数を選ぶ五つの規則

`fit.selected` は誤差の倍率を 1 とした `gap_choices` である。
`gap_choice multiplier fit` で計算済みの曲線に別の倍率を適用できる。
自分で集計した曲線には `gap_select multiplier gaps errors` を使う。
群数は **1 始まり** で、`gaps[0]` が 1 群に対応する。

| フィールド | 選ぶ群数 |
| --- | --- |
| `first` | 次の値が増えなくなる最初の位置。最後まで増えたら末尾 |
| `largest` | 全体の最大値が最初に現れる位置 |
| `first_se` | `first` の値からその位置の誤差に倍率を掛けて引き、そこに届く最初の位置 |
| `global_se` | `largest` の値とその位置の誤差で同様に計算 |
| `tibshirani` | 次の値から次の誤差に倍率を掛けて引き、現在の値がそれ以上になる最初の位置。該当しなければ末尾 |

### 比較用の表を自分で用意する

```yulang
use std::stats::gap::*
use std::stats::medoids::*

my x = [[0.0],[1.0],[6.0],[9.0]]
my split k rows = (pam k rows).labels
my box = gap_box x
my a = gap_sample 42 box
my b = box.gap_sample a.seed
my c = box.gap_sample b.seed
my fit = gap_from_samples 1 3 split [a.values,b.values,c.values] x
my same = gap_original 42 3 1 3 split x
say fit.expected
say same.expected
say same.seed
say c.seed
```

`gap_original` は各列の最小値から最大値まで独立に一様乱数を引く。
上の例は `gap_box` で同じ範囲を一度用意し、`gap_sample` の返した `seed` を次に渡して
標本を三つ作った。`gap_from_samples` で計算した各群数の比較値は `gap_original` と一致する。
ここでは続きの種が 1751246343 になる。

`gap_statistic` は `gap_pca_box` で主成分方向の範囲を使い、標本を元の座標に戻す。
どちらの範囲も `gap_region` で表す。主成分の計算では中心化し、各列の単位を保つ。
行より列が多い場合も扱える。最大特異値に行数・列数の大きいほうと 2 の −52 乗を掛け、
それを超える特異値の軸を使う。各標本につき、使用軸ごとに行数分の乱数を消費する。

### 集計と入力の条件

- `gap_log_w power labels rows` は、群ごとに異なる 2 行のユークリッド距離を
  `power` 乗して、一組一回ずつ合計し、その群の行数で割る。全群の和を半分にした値を
  W として自然対数を返す。`power` は正の整数で、2 のときは中心からの偏差平方和を使う。
- `gap_log_curve power limit split rows` は 1 群から `limit` 群までの log W を返す。
  `split k rows` は行順の整数ラベルを返す関数で、異なるラベルがちょうど k 個必要。
  1 群では関数を呼ばない。候補の上限は行数未満で、W が 0 なら対数を取れないため中止する。
- 参照標本は 2 個以上で、各標本の行数と列数は観測表に合わせる。
  `gap_summary observed curves` は観測表の log W の列と、1 標本 1 行の log W の表から
  `gap_result` を作る。`log_w` と `simulations` が入力値、`expected` が列平均、
  `gaps` が列平均から `log_w` を引いた値、`errors` が標本標準偏差に
  √(1 + 1 / 標本数) を掛けた値である。`seed` は生成したときだけ `just` になり、
  持ち込んだ標本や曲線を集計した場合は `nil` になる。

[R の clusGap と maxSE](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/clusGap.html)
との[照合方法](../../notes/verification/2026-12-27-bioc-clusters.md)も参照。
