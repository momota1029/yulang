# 自作の統計量に使う部品

標準ライブラリの検定や回帰が内部で使っている計算も、名前を選んで取り込める。
検定統計量や分布、対数尤度を自分で書くときに使う。目的に合う完成した関数は[手引き](README.md)にある。

位置は 0 から数える。条件に合わない入力では、理由を示して停止する。

次の例は、ポアソン分布の対数確率を直接計算し、二つの測定値の比に両側 95% の区間を付ける。

```yuami
use std::stats::numeric::*
use std::stats::counts::*
use std::stats::survival::normal_cutoff

say: (exponential(poisson_log_mass 2.0 3.0)*1000.0).round
my estimate = ln(12.0/8.0)
my width = normal_cutoff 0.95 * root(1.0/12.0+1.0/8.0)
say: exponential(estimate-width) < 1.0
```

## 数値の基本計算　`std::stats::numeric`

| 関数 | 結果 |
| --- | --- |
| `finite x`、`magnitude x`、`square x` | 有限かどうか、絶対値、二乗 |
| `root x`、`ln x` | 平方根と自然対数。負の数では停止し、`ln 0.0` は負の無限大になる |
| `exponential x` | 指数関数。`float` の範囲を超えると無限大、または 0 |
| `log1p x`、`expm1 x` | `log(1+x)` と `exp(x)-1`。0 に近い `x` でも桁落ちしない |
| `sigmoid x` | `1/(1+exp(-x))` |
| `interpolate_value a b t` | `a` から `b` への線形補間。`t` が 0 と 1 のとき端の値と一致する |
| `ratio x y` | 整数の比を一度だけ丸めた `float` |
| `probability p`、`positive x` | 値をそのまま返す。0 以上 1 以下、または有限の正の数でなければ停止する |
| `check_values xs`、`same_length xs ys` | 全要素が有限かを確かめる。二つの長さが等しいかを確かめて長さを返す |

`std::stats` の `accumulate` は、補正付きの和を一項ずつ進める。状態は和と補正値の組で、
`xs.fold (0.0,0.0) accumulate` の二つの値を足すと合計になる。
`normalized_weights ws` は、合計が 1 になるように重みを割る。

## 順序と分位点　`std::stats::order`

| 関数 | 結果 |
| --- | --- |
| `stable_order xs` | 小さい順に並べた元の位置。同じ値では元の順を保つ |
| `r_quick_order xs` | R の `quick` と同じ位置の並び。同じ値の順も R に合わせる |
| `insertion right x xs` | 昇順の `xs` に `x` を入れる位置。`right` が `true` なら同じ値の後ろ |
| `quantile_sorted p xs` | 昇順の `xs` の分位点。R の type 7 |
| `quantile_at p n at` | 同じ分位点。`at k` は `n` 件のうち小さい方から `k` 番目の値を返す |
| `twice_ranks xs` | 平均順位の 2 倍。同順位でも整数になる |

```yuami
use std::stats::order::*

say: stable_order [3.0,1.0,3.0,2.0]
say: twice_ranks [3.0,1.0,3.0,2.0]
say: insertion false 2.0 [1.0,2.0,2.0,4.0]
say: quantile_sorted 0.5 [1.0,2.0,3.0,10.0]
```

## 離散分布の計算　`std::stats::counts`

確率 `p` とその補数 `q` を別々に渡す。一方が 0 に近い場合も、その桁を落とさずに計算できる。

| 関数 | 結果 |
| --- | --- |
| `log_choose n k` | 二項係数の対数 |
| `log_rising a k` | `a*(a+1)*…*(a+k-1)` の対数 |
| `binomial_mass n p q k` | 二項分布の確率 |
| `binomial_log_mass n mu nu k` | その対数。`mu` は `n*p`、`nu` は `n*q` |
| `poisson_log_mass r k` | 平均 `r` のポアソン分布の対数確率。`k` は `float` |
| `nb_mass r p q k`、`nb_log_mass r p q k` | 負の二項分布の確率と対数確率。後者の `k` は `float` |
| `binomial_tails n p q k`、`nb_tails r p q k` | `k` 以下の確率と、`k` より大きい確率の組 |
| `count_quantile both u` | `both k` が上の組を返すとき、累積確率が `u` に達する最小の `k` |
| `support m n draws` | 超幾何分布で取りうる最小値と最大値 |

```yuami
use std::stats::counts::*

say: support 5 3 4
say: count_quantile (binomial_tails 10 0.5 0.5) 0.5
```

## 連続分布と特殊関数

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `gamma_tails a x`、`beta_tails a b x y` | `std::stats::special` | 正則化した不完全ガンマ・ベータ関数の下側と上側。`y` は `1-x` |
| `gamma_scale a x` | `std::stats::special` | `x^a exp(-x) / Gamma(a)` の対数 |
| `standard_score p` | `std::stats::special` | 標準正規分布の分位点 |
| `psi_gap x`、`trigamma_gap x` | `std::stats::special` | `log(x)-psi(x)` と `x*psi'(x)-1` |
| `gamma_upper_quantile a rate p`、`f_upper_quantile d1 d2 p` | `std::stats::dist` | 上側確率が `p` になる値 |
| `quantile_positive both p` | `std::stats::dist` | 正の値を取る分布の分位点。`both x` は下側と上側の確率の組 |
| `log_ratio x s`、`scale_exp s t` | `std::stats::dist` | `log(x/s)` と `s*exp(t)` |
| `gamma_shape gap` | `std::stats::fitting` | `log(a)-psi(a)` が `gap` になる形状母数 `a` |
| `nb_size_score r mu x`、`nb_size_information r mu x` | `std::stats::count_fitting` | 平均を固定した負の二項分布の、形状母数についてのスコアと観測情報量 |

## 検定と区間

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `differences xs ys` | `std::stats::infer` | 対応する値の差 |
| `confidence_tail level`、`normal_cutoff level` | `std::stats::infer`、`std::stats::survival` | 片側に残る確率、両側区間に使う正規分布の臨界値 |
| `proportion k n` | `std::stats::infer` | 成功の割合。件数が範囲外なら停止する |
| `anova_sums groups` | `std::stats::infer` | 群の数、観測数、群内平方和、群間平方和 |
| `contingency_totals table` | `std::stats::infer` | 行数、列数、列ごとの合計、総計 |
| `rank_dominance xs ys` | `std::stats::infer` | U 統計量、二つの群の大きさ、全体の順位 |
| `group_ranks groups` | `std::stats::infer` | 群の数、順位の平均、群ごとの平均順位、順位の分散 |
| `coefficient_estimates b se critical survival` | `std::stats::report` | 係数の統計量、両側の p 値、区間 |
| `bounds level estimates errors` | `std::stats::mixed` | 正規近似の下限と上限 |

```yuami
use std::stats::infer::*

say: anova_sums [[1.0,3.0],[5.0,7.0]]
say: differences [5.0,7.0] [1.0,3.0]
```

## 乱数を使う検定　`std::stats::sample`

`validate seed n` は、種と回数が範囲内かを確かめる。
`draw seed n` は、次の種と `n` 未満の位置の組を返す。
`draw_sequence seed n generate` は `generate seed i` を順に呼び、最後の種と値の列を返す。
`monte_carlo seed repetitions observed generate` は、`generate seed` が作る統計量のうち、
絶対値が観測値の絶対値以上になる回数から p 値を求める。

```yuami
use std::stats::sample::*

my (next_seed,first) = draw 7 10
my trial = draw_sequence 7 3: \seed _ -> draw seed 10
say: trial.values[0] == first
```

## モデル

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `fisher_scoring limit rows offset base terms` | `std::stats::model` | 自作の一般化線形モデルを、反復重み付き最小二乗で当てはめる |
| `poisson_terms z y` | `std::stats::model` | `terms` の例。線形予測子 `z` から、重みの平方根、標準化した残差、逸脱度の半分を返す |
| `predict_row fit row` | `std::stats::model` | 当てはめた結果で 1 行を予測した線形予測子 |
| `interaction_design left right design rows` | `std::stats::model_data` | 二つの列の交互作用を加えた計画と行 |

`terms i z` には観測の位置 `i` も渡される。応答は外側の配列から読む。

## 行列と距離

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `inner x y`、`difference x y` | `std::stats::matrix` | 内積、要素ごとの差 |
| `forward_substitute lower b` | `std::stats::matrix` | 対角成分が正の下三角行列について `L x = b` を解く |
| `matrix_dimensions rows`、`distance_squared x y` | `std::stats::multivariate` | 行数と列数、ユークリッド距離の二乗。行の長さが揃わない表では停止する |
| `l2 x y`、`points rows` | `std::stats::distance` | ユークリッド距離、それを使う観測の集まり |
| `distance_reader space` | `std::stats::distance` | 二つの位置から距離を返す関数 |
| `slot n i j` | `std::stats::distance` | 上三角だけを並べた距離の列での、組 `(i,j)` の位置 |
| `best_class scores` | `std::stats::classification` | 最大の得点の位置。同点なら最初の位置 |
| `tree_layout tree` | `std::stats::cluster` | 樹形図の葉の順 `order` と、各葉が最初に結合する高さ `heights` |
| `landmark_cover_from_rows n start count prepare` | `std::stats::ordination` | 離れた代表点を順に選ぶ。`prepare h i` は代表点と、そこからの距離を返す関数の組 |

重み付きの共分散行列は、列の並びから直接求められる。`std::stats::weights` の
`corrected_matrix weights columns` は不偏補正、`population_matrix weights columns` は重みの合計を分母に使う。
`repeated_matrix counts columns` は整数の反復回数、`relative_correlations weights columns` は相関行列。
1 列には `exact_weighted_mean weights xs` と `exact_weighted_pvariance weights xs` を使う。

## 表と列

| 関数 | モジュール | 結果 |
| --- | --- | --- |
| `strip_bom text` | `std::stats::table` | 先頭の BOM を除いた文字列 |
| `delimited_rows separator text` | `std::stats::table` | 引用符を解釈した行と欄 |
| `check_table table` | `std::stats::table` | 列名の重複と行の長さを調べる |
| `column_index name table`、`indexed_names indices table` | `std::stats::table` | 列名の位置、位置に対応する列名 |
| `is_missing cell` | `std::stats::table` | 空欄か `NA` なら `true` |
| `parse_number cell name row`、`parse_integer cell name row` | `std::stats::table` | 数値への変換。失敗すると列名と行番号を示す |
| `count_cells name table` | `std::stats::table` | 0 以上の件数の列。欠測の位置も返す |
| `render_delimited separator n row` | `std::stats::frame` | `row i` の欄を必要に応じて引用符で囲んだ `n` 行の文字列 |
| `assemble ids columns` | `std::stats::missing` | 列の並びから、選んだ位置の行を作る |
| `frame_positions names frame` | `std::stats::dataframe` | 列名の位置 |
| `frame_numbers column` | `std::stats::dataframe` | 数値列を `array float` に変換する |
| `gather_field ids column`、`append_field a b`、`renamed_field name column` | `std::stats::dataframe` | 行の選択、同じ型の列の連結、改名 |
| `subtract_rows series prior`、`compare_rows series prior` | `std::stats::dataframe` | 両方に値がある行の差、値が違うかどうか |
| `true_positions mask` | `std::stats::dataframe` | `true` の位置 |
| `moving_mean k xs`、`moving_sd k xs` | `std::stats::sliding` | 連続する `k` 件ごとの平均と標準偏差 |

```yuami
use std::stats::table::*
use std::stats::frame::render_delimited

my table = delimited_rows "," "site,count\na,3\nb,NA\n"
say: column_index "count" table
say: is_missing table[2][1]
print: render_delimited "," 2: \i -> ["%{i}","a,b"]
```
