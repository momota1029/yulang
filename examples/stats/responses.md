# 件数や試行数を含む表からモデルを作る

## どの列を一緒に使うか　`std::stats::responses`

[実行例](responses.yu)では、同じ表を使って「3 時間に何件起こるか」と「1 回の試行で成功する確率」を
別々に推定する。必要な列が違うため、欠測を除いた後の行も違う。列と行はともに 0 始まり。
行番号は見出しを除いて数える。

| 関数 | 返り値 | `s.fit` に渡す関数の例 |
| --- | --- | --- |
| `count_frame y xs groups t` | `count_sample` | `poisson_glm 60`、`glm_nb 60` |
| `exposure_frame y time xs groups t` | `exposure_sample` | `poisson_exposure 60`、`glm_nb_exposure 60` |
| `trial_frame hits trials xs groups t` | `grouped_trial_sample` | `binomial_glm 60`、`binomial_probit 60`、`binomial_cloglog 60` |

`y`、`time`、`hits`、`trials` は列番号。`xs` は数値列、`groups` はカテゴリ列の番号のリスト。
表 `t` を最後に渡す。`std::stats::methods` の `CountResponses` を開くと、表を先頭に置いて呼べる。
[一般化線形モデル](glm.md)の反復上限は例では 60。予測の前に収束を確かめる。

### 観測時間をそろえて件数を予測する

```yulang
use std::stats::methods::*
use std::stats::glm::*

my t = [["count","x","group","hours"],
         ["2","0","A","1"],["3","0","B","2"],["7","NA","A","100"],
         ["1","1","A","1"],["5","1","B","1"],
         ["8","2","A","2"],["8","2","B","1"],["5","1","C","NA"]]
my s = t.exposure_frame 0 3 [1] [2]
say (s.indices,s.exposure,s.design.levels)
my fit = s.fit (poisson_exposure 60)
my next_table = [["group","hours","x"],["A","3","1"],["NA","4","2"],["B","3","1"]]
if fit.converged:
    my p = s.predict_on fit next_table
    say: p.values.restore_column 3 p.indices
```

- `s.indices` は `[0,1,3,4,5,6]`。3 行目の 100 時間は使わない。末尾の C も学習時の水準に含めない。
  `fit_rates estimator s` は `estimator s.exposure s.rows s.y` を計算する。
- `exposure_rows s next_table`（`s.transform next_table`）は新しい表から説明変数と観測時間をそろえる。
  学習時の見出しを使うため、列を並べ替えてもよい。観測時間は有限の正の数で、予測時も同じ単位にする。
- `exposure_predictions fit s next_table`（`s.predict_on fit next_table`）は新しい観測時間を使う。
  予測件数は A で約 6、B で約 12。間の行はグループが欠測なので `present` が偽になる。
  `fit.predict s.rows` は単位時間あたりの値を返す。学習時の各行の観測時間を含む当てはめ値は `fit.fitted`。

### 成功数と試行数から確率を推定する

```yulang
use std::stats::glm::*
use std::stats::responses::*

my rows = [["hits","x","n"],["1","0","2"],["1","1","3"],["NA","2","6"],["3","1","4"]]
my s = trial_frame 0 2 [1] [] rows
my fit = fit_trials (binomial_glm 60) s
say (s.indices,s.y,s.trials)
if fit.converged:
    say: s.predict_on fit [["x"],["0"],["1"]]
    say: s.aligned fit.fitted
```

試行数の列には成功と失敗を合わせた回数を入れる。正の整数とし、成功数が試行数を超える行は使えない。
`fit_trials estimator s` は `estimator s.rows s.y s.trials` を計算する。
予測は 1 試行あたりの成功確率で、例では 1/2 と 4/7 になる。予測用の表に試行数や成功数は不要。

### 件数をそのまま使う

```yulang
use std::stats::glm::*
use std::stats::responses::*

my t = [["y","x"],["0","0"],["4","0"],["3","1"],["5","1"]]
my s = count_frame 0 [1] [] t
my fit = fit_counts (poisson_glm 60) s
if fit.converged:
    say: s.predict_on fit [["x"],["0"],["1"]]
```

`fit_counts estimator s` は `estimator s.rows s.y` を計算する。ここでは同じ時間に観測したものとし、
`x` が 0 なら 2 件、1 なら 4 件が予測値となる。

3 種類とも `s.interact left right` で元の列番号を指定して交互作用を追加できる。
`s.aligned values` で学習に使った行の値を元の行に戻せる。カテゴリは完全な行での初出順で先頭を基準にする。
対比を指定する `contrasted_count_frame`、`contrasted_exposure_frame`、`contrasted_trial_frame` は、
最初の引数に[対比を作る関数](model_data.md)を追加する。

応答の列にカテゴリのラベルが入っている場合は、
[ラベルの付いた表から予測する](categorical.md)の `label_frame` を使う。

### 整数列だけを取り出す

`std::stats::table` の次の関数にも `DataSelection` のメソッドがある。
空欄と `NA` は欠測として `present` が偽になる。`required_` で始まる関数は欠測があれば停止する。

```yulang
use std::stats::methods::*

my t = [["id","count"],["9007199254740993","0"],["-31","NA"],["8","1.20e2"]]
say: t.required_integer_column_at 0
say: t.count_column_at 1
```

- `integer_column_at` と `required_integer_column_at` は符号付きの整数を読み、識別子にも使える。
- `count_column_at` と `required_count_column_at` では、件数と試行数を 0 以上 2⁵³ 以下に限る。
  小数点や指数があっても整数なら読める。十進の値を整数の比として調べるので、
  `1.00000000000000001` を 1 件と解釈することはない。
- 小数が入っている行は、ほかの列が欠測でもエラーになる。
  読み込む数値は[表の数値変換](README.md)と同じ長さ・指数の上限に従う。
