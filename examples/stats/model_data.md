# 表からモデルを作り、別の表で予測する

## 説明変数をそろえる　`std::stats::model_data`

[一連の実行例](model_data.yu)では、学習用の表から応答、数値変数、カテゴリ変数を取り出す。
列は左から 0 始まり。行は見出しを除いた先頭を 0 とする。
`model_frame` への引数は、応答の列番号、数値列のリスト、カテゴリ列のリスト、表の順。
メソッドで呼ぶ場合は表をレシーバにする。

```yulang
use std::stats::methods::*
use std::stats::model::*
use std::stats::prediction::*
use std::stats::table::*

my t = delimited "," "y,x,group\n3,0,A\n1,0,B\n5,1,A\n4,1,B\n7,2,A\n7,2,B\n9,3,A\n10,3,B\n15,NA,A\nNA,2,C"
my s = (t.model_frame 0 [1] [2]).interact 1 2
my fit = s.fit lm
say s.summary
say fit.coefficients
my next_table = delimited "," "group,x\nA,4\nNA,2\nB,1"
my pred = s.predict_on (as_predictor fit) next_table
say pred
say: pred.values.restore_column 3 pred.indices
```

`fit.coefficients` は丸めを除き `[3,2,-2,1]`。A の直線は `3 + 2x`、B の直線は `1 + 3x` となる。
新しい表は列順が逆で、応答の列がない。`pred.indices` が `[0,2]`、`pred.values` が `[11,4]` となる。
`restore_column n indices values` で欠測を含む長さ `n` の列に戻せる。`present` が偽の位置は計算から除く。
学習時と同じ行に戻すなら `s.aligned fit.residuals` のように書ける。

件数や試行数を整数のまま扱う場合は、[件数や試行数を含む表](responses.md)も参照。

### モデルに渡るデータ

- `model_sample` の `rows` が切片を含まない説明変数の行列、`y` が応答、`indices` が元の行番号。
  選択した列の空欄と `NA` を同時に除く。数値として壊れたセルは他の列が欠測でもエラーになる。
  `fit_frame estimator s`（`s.fit estimator`）は `estimator s.rows s.y` を計算する。
- `s.design` は再利用可能な `table_design`。学習時の見出し、完全な行に現れた水準の初出順、
  対比行列、モデルの列のまとまりを保持する。数値列、カテゴリ列の対比、追加した積の順に並ぶ。
  `terms` は元の列番号、`blocks` は対応する行列の列番号。切片はこの番号に含めない。
- `add_interaction left right s`（`s.interact left right`）は元の表で選んだ 2 列の間の
  積を追加する。対比が複数列なら左の列が先に変わる。異なる組を順に追加できる。
  `frame_sequential_anova`（`s.sequential_tests`）と `frame_partial_anova`（`s.partial_tests`）は
  [分散分析](anova.md)に各ブロックの幅を渡す。交互作用を含めた主効果の解釈は対比に依存する。
- `design_rows s.design table`（`s.transform table`）は見出しを照合し、学習時と同じ変換を行う。
  必要な見出しがない場合や、予測対象の行に未知の水準がある場合は停止する。`table_predictions model s.design table`
  は `Predictor` で予測し、保持した行番号も返す。学習用の行だけで変換を決め、検証用の表に適用する。
  `ModelFrames` から関数と同名のメソッドも利用できる。

### 対比の変更

`model_frame` は各カテゴリの先頭の水準を基準にする。`contrasted_frame` では、元の列番号と
観測された水準数を受け取る関数で対比を指定する。切片と合わせてフルランクになる `k` 行 `k−1` 列の
行列を返す。[対比の種類と積の作り方](design.md)も参照。

```yulang
use std::stats::methods::*
use std::stats::design::*

my t = [["y","group"],["1","A"],["4","B"],["2","C"],["5","A"]]
my coding column k = sum_contrasts k
my s = t.contrasted_frame coding 0 [] [1]
say s.design.levels
say s.rows
```

### 列番号を使う小さな関数

- `std::stats::table` の `column_at` は生のセル、`numeric_column_at` は数値と欠測マスクを返す。
  `required_column_at` は欠測を許さず数値列を返す。
- `std::stats::frame` の `select_columns_at` は指定した列順で見出し付きの表を作る。
- `std::stats::missing` の `complete_rows_at` は数値列を一緒に選択し、完全な行と元の行番号を返す。
  `fit_imputer_at stat indices table` は学習データから補完値を求める。`impute_rows` による再利用では
  学習時の見出しで列を対応付ける。
