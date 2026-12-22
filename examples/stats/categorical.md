# いくつかの選択肢から一つを選ぶモデル

## 多項ロジットと順序回帰　`std::stats::categorical`

[集計された回答の例](categorical.yu)では、選択肢を `[20,-7,310]` の順に並べる。
このリストは、集計表の列順と予測確率の列順を決める。順序モデルでは同時に低い順を表す。
番号の大小や観測順には依存しない。

```yulang
use std::stats::methods::*

my levels = [20,-7,310]
my x = [[-2],[-1],[0],[1],[2]]
my counts = [[8,2,1],[7,4,2],[4,8,5],[3,2,5],[2,2,7]]
my m = x.grouped_ordinal_logit 100 levels counts
say m.summary
if m.converged:
    say: m.predict_proba [[0],[1]]
    say: m.change 0 0 1 x
```

最後の出力は約 `[-0.142,-0.026,0.168]`。第 1 列の値を 0 から 1 に変えると、
最後の選択肢の予測確率が約 16.8 パーセントポイント上がる。3 成分の和は丸めを除いて 0 になる。

| 応答の扱い | 1 観測 1 行 | 条件ごとの度数表 |
| --- | --- | --- |
| 順序を仮定しない | `multinomial_logit` | `grouped_multinomial` |
| 比例オッズ | `ordinal_logit` | `grouped_ordinal_logit` |
| 累積正規確率 | `ordinal_probit` | `grouped_ordinal_probit` |

どの関数も `limit levels rows response` の順に渡す。`limit` は BFGS の反復上限。
`rows` には切片を入れない。`response` は前者が各行の整数 ID、後者が非負整数の行列である。
各行の合計は正、すべてのカテゴリに観測が必要。集計した場合の `n` は総人数で 2⁵³ 以下とする。
順序モデルの初期閾値は、累積人数と残りの人数のうち小さい方を整数のまま求めてから確率に直す。
これにより、最後のカテゴリに 1 人だけ残る場合にも確率の和を 1 に丸めてしまうのを避ける。
対数尤度も各人の対数確率を足す。度数表を多項分布の一つの事象として数える組合せ係数は含めない。

### 係数の読み方

`categorical_model` は `CategoryLevels`、`CoefficientModel`、`LikelihoodFit` に対応する。
`category_ids` はモデルの ID を列順に返す。`CategoricalRegression` のメソッドは
`std::stats::methods` を導入して使う。

- 多項ロジットは最初の選択肢を基準とする。`coefficients` には 2 番目以降の各選択肢について
  「切片、傾き」の組を順に並べる。対応する線形予測子は基準に対する確率比の対数である。
- 順序回帰は `P(Y ≤ j | x) = F(cⱼ − xβ)` と置く。`coefficients` は共通の傾き `β`、
  続いて昇順の閾値 `c`。傾きが正なら大きい順位に移りやすい。`F` はロジスティック分布
  または標準正規分布の累積分布関数。推定中は閾値の差の対数を使う。
- `vcov` と `stderr` は元の単位と閾値に戻した観測情報量に基づく。
  `converged` は数値最適化の判定。得られた係数で全観測が厳密に分離する場合は停止する。
  準完全分離の包括的な検査は行わない。極端な係数や標準誤差にも注意する。

### 予測と評価

```yulang
use std::stats::methods::*

my levels = [4,-1,8]
my x = [[0],[0],[1],[2],[2],[3],[3],[1],[0],[1],[2],[3]]
my y = [-1,4,4,8,-1,4,8,8,8,-1,4,-1]
my m = x.multinomial_logit 100 levels y
my pred = m.predict x
say: y.confusion_counts levels pred
say: m.loss x y
say: m.marginal_effects x
```

- `category_probabilities`（`m.predict_proba`）と `category_log_probabilities`（`m.predict_log_proba`）は
  行ごとの確率および自然対数を返す。極端な値の対数には後者を使う。`fitted` は学習時の行ごとの確率。
- `predict_categories`（`m.predict`）は最大確率の ID を返す。同率ならリストの先頭側を選ぶ。
  `category_accuracy`（`m.score`）は正解率、`category_loss`（`m.loss`）は平均負対数確率。
  `confusion_counts levels actual predicted` は行が正解、列が予測の混同行列である。
- `category_margins`（`m.marginal_effects`）は各予測確率の偏微分を入力行で平均し、
  カテゴリを行、説明変数を列に並べる。`category_change index before after m rows` は指定列を
  二つの値に置き換えた確率の差（後 − 前）を同様に平均する。列番号は 0 始まり。
  どちらも予測を求めた各行を等しく重み付けする。集計表の人数を自動的には掛けない。

### ラベルの付いた表から予測する

応答にラベルを使う場合は、`std::stats::responses` の `label_frame` が
説明変数と応答の両方がそろった行を選ぶ。この例では B、A、C の順に現れ、ID は 0、1、2 となる。
説明変数の値がない行にしか現れない Z は水準に加えない。

```yulang
use std::stats::methods::*
use std::stats::categorical::*

my data = [["x","label"],["0","B"],["0",""],["0","A"],["0","A"],["0","C"],
           ["NA","Z"],["1","A"],["1","B"],["1","C"],["1","C"],["2","NA"]]
my s = data.label_frame 1 [0] []
say (s.levels,s.indices)
my m = s.fit_in [1,0,2] (multinomial_logit 100)
my future = [["x"],["0"],["NA"],["1"]]
if m.converged:
    say: s.predict_on m future
    say: s.probabilities_on m future
```

`m` の確率の列は指定した ID 順で A、B、C に対応する。予測対象は 0、2 行目、
最も確率の高いラベルは順に A、C となる。0 行目で A の確率は約 0.5。
`s.levels` では A が 2 番目なので、確率を読むときには返り値の `levels` を使う。

- `label_frame response xs groups table` は [表からのモデル構築](model_data.md)と同じ列の指定を受け取る。
  `contrasted_label_frame` では最初の引数に対比を作る関数を追加する。
  `label_sample` の `levels` は応答のラベル、`y` は対応する ID、`indices` は元の行番号。
  空欄と `NA` は欠測で、水準は少なくとも 2 個必要になる。
- `fit_labels estimator s`（`s.fit estimator`）は初出順の ID を使う。
  `fit_category_order ids estimator s`（`s.fit_in ids estimator`）では全 ID を一度ずつ指定する。
  順序回帰では意味のある順、例えば低い評価から高い評価の順にする。
- `label_predictions m s table`（`s.predict_on m table`）は `indices`、`ids` と予測ラベル `values` を返す。
  `label_probabilities m s table`（`s.probabilities_on m table`）は `indices`、列のラベル `levels`、
  確率の行列 `values` を返す。いずれも `m` の学習に使った `s` と組み合わせる。
  これらの関数と同名のメソッドは `std::stats::methods` の `LabelResponses` から使える。
