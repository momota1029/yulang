# 件数の内訳から群を推定する

ある地点で、徒歩、バス、電車を使った人数を記録したとする。利用者数の異なる地点を、
三つの交通手段の構成が似ているかどうかでまとめたい。`std::bioc::dmm` は
行を地点、列を交通手段とする整数の表に、ディリクレ多項分布の混合モデルを当てはめる。
割合に丸める必要はない。各行の合計を所与として、その内訳の確率を求める。

## 3 群で学習し、新しい地点を分類する

`CountMixtures` のメソッドは二重の `array` と `list` で使える。次の 18 地点は架空の例である。
`fit_dmm` の引数は乱数の種と群数。`dmm_fit` の `model` を保存しておけば、
`predict_dmm` で別の行を繰り返し分類できる。交通手段の列順は学習時とそろえる。

```yulang
use std::bioc::dmm::*
my x:array (array int) = [
    [32,5,3],[19,7,1],[26,2,5],[20,7,8],[36,4,6],[17,2,4],
    [6,32,3],[3,19,8],[5,26,2],[8,23,3],[2,33,6],[4,17,2],
    [5,5,27],[1,2,19],[1,8,21],[9,7,30],[3,6,25],[4,3,16]
]
my fit = x.fit_dmm 39 3
say (fit.converged,fit.labels)
my fresh = [[20,2,1],[2,19,3],[1,0,22],[7,7,7],[0,0,0]]
my p = fresh.predict_dmm fit.model
say p.labels
say (p.posterior[0][0] > 0.99,p.posterior[3][0] > 0.99)
say (p.log_prob[4],p.posterior[4][0] == fit.model.weights[0])
```

```text
(true, [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2])
[0, 1, 2, 0, 2]
(true, false)
(0.0, true)
```

最初の地点と 4 番目の地点は両方とも群 0 になった。最初の地点で群 0 の確率は 99% を超える。
三つの手段が同数の 4 番目ではそこまで高くない。分類の確かさには `posterior` を使う。

- `dmm_prediction.posterior[i][c]` は行 `i` が群 `c` に属する確率。
  `labels[i]` は最大の群番号で、0 始まり。同点では最初の群を選ぶ。
  `log_prob[i]` は全群を合わせたときにその内訳が出る確率の自然対数である。
- 合計 0 件なら `log_prob` は 0、所属確率は各群の重みと同じになる。
  最後の地点の群番号 2 は最も重みが大きい群を指す。移動手段を推定する根拠はない。
- `dmm_model` の `weights` は群の重み、`alpha[c]` は各群の正の母数。
  `dmm_means` は行ごとに合計を 1 にした平均構成、`dmm_totals` は母数の行和を返す。
  同じ平均構成なら、行和の大きい群ほど地点間での構成比のばらつきが小さい。

## 初期値を決める、再開する、群数を比較する

`count_mixture` では重みと母数を直接指定できる。重みは非負で、少なくとも一つは正とし、
全体の合計が 1 になるように正規化する。次の例では、上限 1 回で学習を止め、
更新後の母数と重みを使って続きを計算する。

```yulang
use std::bioc::dmm::*
my x = [[28,1],[25,2],[18,4],[2,20],[1,25],[3,18]]
my initial = count_mixture [1.0,1.0] [[3.0,1.0],[1.0,3.0]]
say initial.dmm_means
say initial.dmm_totals
my a = x.fit_dmm_from 1 1.0e-8 initial
my b = x.fit_dmm_from 30 1.0e-8 a.model
say (a.converged,b.converged)
say (b.scores.nle < a.scores.nle,b.labels)
my candidates = x.select_dmm 4 [1,2]
say (candidates.groups,candidates.converged)
case candidates.selected:
    nil -> say "none"
    just f -> say (builtin::length f.model.weights)
```

```text
[[0.75, 0.25], [0.25, 0.75]]
[4.0, 4.0]
(false, true)
(true, [0, 0, 0, 1, 1, 1])
([1, 2], [true, true])
1
```

- `x.dmm_start seed k` は各行の比率から [k-means++](minibatch.md) で `k` 行を選ぶ。
  合計 0 件の行は一様な比率とする。比率 `v` に対し初期母数を `1 + 12v` とし、群の重みは均等にする。
- `x.fit_dmm_with limit tolerance seed k` は反復上限と許容誤差を指定する。
  `x.fit_dmm seed k` の既定値は 150 回と `1.0e-6`。`x.fit_dmm_from limit tolerance initial`
  はモデルを初期値とする。各群の重みの変化の絶対値と、各母数の変化の絶対値を
  `1 + 更新前の母数` で割った値がすべて許容誤差以下になったとき `converged` を真にする。
  収束の有無によらず、`posterior` と `labels` は最後のモデルで計算し直す。
- `x.select_dmm seed choices` は候補ごとに同じ種から学習を始め、収束した候補のうち
  BIC が最小のものを選ぶ。返り値 `dmm_comparison` の `groups`、`scores`、`converged` は候補順。
  `selected` は選ばれた `dmm_fit` で、該当がなければ `nil`。同点なら候補の先頭を優先する。
  `x.select_dmm_by criterion seed choices` には `dmm_criteria` から `opt float` を返す関数を渡す。
  `nil` の候補は除き、値の小さい順に選ぶ。例えば `my criterion (s:dmm_criteria) = just s.aic` と書ける。

## 評価値と計算の範囲

`x.score_dmm model` と `fit.scores` は `dmm_criteria` を返す。
[DirichletMultinomial](https://bioconductor.org/packages/release/bioc/manuals/DirichletMultinomial/man/DirichletMultinomial.pdf)
との比較には、群数 `k`、列数 `p`、行数 `n`、自由な母数の数 `d = k(p+1) − 1` を用いる。

| フィールド | 計算 |
| --- | --- |
| `log_likelihood` | 多項係数を含む行の対数確率の和 |
| `nle` | 対数尤度と各母数の対数事前密度の和に負号を付けた値。事前分布は形 1.1、率 0.1 のガンマ分布 |
| `aic`、`bic` | 同パッケージの尺度で `nle + d` と `nle + d log(n)/2`。通常の最尤推定の AIC、BIC と数値を比較できない |
| `laplace` | 所属確率を固定し、対数母数と和が 1 の重みから求める条件付きの近似。`nle + log(det H)/2 − d log(2π)/2`。曲率が正定値でない場合や重みが 0 の場合は `nil` |

初期値によって解や群番号は変わる。収束判定は局所的な変化を調べる。
`laplace` は R の `DirichletMultinomial` 1.48.0 とは多群で計算が異なる。
[照合記録](../../notes/verification/2026-12-27-bioc-clusters.md#件数の混合モデル)も参照。

入力は 1 行以上、2 列以上の非負整数の長方形で、各行の合計は 2 の 53 乗まで。
学習には正の件数を一つ以上含め、群数は 1 から行数までとする。
計算は倍精度で行う。短い積は列ごとに最大 256 件までの部分和を使い、
それより大きな件数は対数ベータ関数とディガンマ・トリガンマ関数で扱う。
表と所属確率の全体をメモリに持つ。
