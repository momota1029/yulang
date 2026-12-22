# 残差、予測力と構造変化を調べる

## 回帰の診断　`std::stats::model_tests`

[実行例](model_tests.yu)で使う `rows` は切片列を含まない数値行列、`y` は応答、
`errors` は残差を表す。時系列では等間隔の観測を時刻順に渡す。
`std::stats::methods` の `ModelTests` から同名のメソッドも使える。

```yulang
use std::stats::methods::*

my x = [[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12]]
my y = [2,4,3,5,5,8,9,9,13,10,15,11]
my e = (x.lm y).residuals
say: x.breusch_pagan e
say: x.white_test e
say: e.arch_test 2
say: x.breusch_godfrey 2 y
say: x.reset_test 3 y
```

次の検定は `statistic`、`df`、`p_value` に LM 統計量と漸近カイ二乗検定の結果を、
`f_statistic`、`residual_df`、`f_p_value` に補助回帰の F 検定の結果を格納する。

- `breusch_pagan rows errors` は残差二乗を説明変数に回帰し、Koenker の
  学生化統計量 nR² を使う。`breusch_pagan_normal` は正規誤差を仮定した原型を使う。
- `white_test rows errors` は二乗と交差積も加える。たとえば 0/1 の列の二乗は元の列と同じなので、
  定数と線形従属を除いた列数を自由度とする。2 回の直交化の後、残った長さが元の長さの
  10⁻¹² 以下の列を従属とみなす。説明変数が多いと二次項の数が急増する。
- `arch_test lag errors` は残差二乗を直前 `lag` 個の残差二乗に回帰する。
  初めの `lag` 観測を除いた件数を n として、`arch_lm lag adjustment errors` では
  LM 統計量だけを (n − adjustment)R² に変える。
- `breusch_godfrey lag rows y` は切片を含む最小二乗回帰から残差を求め、
  元の説明変数を残したまま、残差のラグの効果を調べる。標本開始前の残差は 0 とする。

`reset_test degree rows y` は当てはめ値の 2 次から `degree` 次までを追加し、
まとめて F 検定する。追加した列も含めてフルランクであることが必要である。

## 系列の向きと標本を分ける位置

```yulang
use std::stats::model_tests::*

my x = [1,2,7,2,4,2,5,2,7,9,9,1,7,5,0,8,1,2,4,2,1,2]
my y = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
my rows = x.map: \v -> [v]
say: granger_test 2 x y
say: chow_test 11 rows y
say: goldfeld_quandt 8 10 rows y
```

- `granger_test lag x y` は `y` の過去を調整した上で、`x` の過去が `y` の線形予測に
  寄与するかを F 検定する。介入の因果効果は示さない。`granger_lags limit x y` が返す列は
  ラグ 1 から `limit` の順。各ラグで標本範囲が変わり、p 値は多重性未調整である。
- `chow_test split rows y` はあらかじめ指定した位置で標本を分け、切片と傾きが
  前後で等しいかを等分散の仮定で検定する。最初の `split` 行の係数が `before`、
  残りが `after`、`difference` は後者から前者を引いた値である。
- `goldfeld_quandt end start rows y` は最初の `end` 行と添字 `start`（0 始まり）以降で
  個別に回帰し、後半の残差分散を前半の残差分散で割る。間の行は使わない。
  `p_value` は両側、`increasing`、`decreasing` はそれぞれ分散の増加と減少を対立仮説にした片側確率である。
