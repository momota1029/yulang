# 処置効果と共変量バランス

## 傾向スコアと重み　`std::stats::causal`

[バランスの確認から交差適合まで](causal.yu)。処置群を 1、対照群を 0 とする列 `d`、
処置前の共変量の行列 `x`、結果の列 `y` は同じ行順に並べる。
`propensity_scores limit x d` は切片付きロジスティック回帰で処置確率を求める。
外部で推定した確率の列 `p` も使える。両群が存在し、全行で 0 < p < 1 が必要。
`propensity_support bound p` は閉区間 [bound, 1−bound] に入る行の添字を返す。
対象を絞ると推定する母集団も変わり得るため、除外や確率の切り詰めは自動で行わない。

```yulang
use std::stats::causal::*
use std::stats::methods::*

my x = [[0],[1],[2],[3],[4],[5]]
my d = [0,1,0,1,1,0]
my y = [1,3,3,6,5,4]
my p = x.propensity_scores 50 d
my w = d.ate_weights p
say: x.balance_table w d
say: (d.ipw_ate p y).summary
say: (weighted_effect w d y).interval 0.95
```

| 関数（引数は `d p`） | 処置群の重み | 対照群の重み | 対象 |
| --- | --- | --- | --- |
| `ate_weights` | 1/p | 1/(1−p) | 全体 |
| `att_weights` | 1 | p/(1−p) | 処置群 |
| `atc_weights` | (1−p)/p | 1 | 対照群 |
| `overlap_weights` | 1−p | p | 重なりの大きい集団 |
| `matching_weights` | m/p | m/(1−p) | m = min(p, 1−p) で重み付け |
| `stabilized_weights` | r/p | (1−r)/(1−p) | r は標本の処置割合 |

`balance_table w x d` は列別に群平均、重み付き群平均、差を返す。
標準化には重み付け前の両群の標本分散を等分に平均し、その平方根を使う。
`smd` と `weighted_smd` は分母が正の列だけを `standardized_columns` の順に並べる。
生の差 `difference` と調整後の差 `adjusted` は全列で返す。
`weight_ess w` は重みの和の二乗を二乗和で割った有効標本数。
バランス表はこれを群ごとに返す。各群に 2 行以上が必要。

`weighted_effect w d y` は群別に正規化した加重平均の差を求める。
`ipw_ate`、`ipw_att`、`ipw_atc`、`overlap_effect` の引数は `d p y`。
結果の `treatment_effect` には 2 つの平均、差 `estimate`、影響関数の値 `influence`、
標準誤差 `stderr` がある。`effect_interval level result` は両側の正規近似区間。
独立な行を仮定し、標準誤差を影響関数の二乗和の平方根 / n とする。
加重平均の差では重みを固定して計算し、傾向スコア推定の不確かさは含めない。

### 結果回帰と交差適合

処置を全員に割り当てた場合の予測値を `a`、誰にも割り当てない場合の予測値を `b` とする。
`regression_ate a b` は予測差の平均。`augmented_outcomes d p a b y` は群別の予測に
観測された群の残差を逆確率で重み付けして足す。`aipw_ate d p a b y` はこの差の平均と
標準誤差を求める。`aipw_att d p b y` は対照群の結果回帰、
`aipw_atc d p a y` は処置群の結果回帰のみを要する。

```yulang
use std::stats::causal::*

my x = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my d = [1,1,0,1,0,0,1,0,1,0,1,0]
my y = [3,4,5,4,2,2,3,1,6,5,8,5]
my ids = [0,1,2,1,2,0,2,0,0,1,1,2]
my fit = crossfit_aipw 50 ids x d y
say fit.ate.summary
say: fit.ate.interval 0.95
```

`crossfit_aipw` はロジスティック回帰と群別の線形回帰を学習用の行だけで当てはめ、
保留行への予測 `propensity`、`treated`、`control` と `ate`、`att`、`atc` を返す。
`ids` は 0 始まりで欠番のない分割番号。各学習集合に両群と十分な行数が必要。
`crossfit_nuisance ids propensity outcome x d y` は学習関数を差し替える入口。
両関数とも学習用の行列と応答、保留行の行列を受け取り、保留行順の予測列を返す。
特徴変換の学習もこの関数の中で行う。

因果効果として解釈するには一致性、観測した共変量の下での交換可能性、
処置の重なりなどを分析設計から検討する。二重ロバスト推定でも、未観測の交絡、
極端な重み、少数標本、標準誤差の近似精度には注意が必要。
交差適合だけで信頼区間の被覆が保証されるわけではない。

### 2 群 2 時点の差の差

```yulang
use std::stats::causal::*

my d = [0,0,0,1,1,1]
my paired = difference_in_differences d [1,2,3,4,5,6] [3,3,6,7,9,11]
say paired.summary
say: paired.interval 0.95
my group = [0,0,0,0,1,1,1,1]
my post = [0,0,1,1,0,0,1,1]
say: (repeated_did group post [1,3,4,6,2,4,9,11]).test
```

`difference_in_differences d before after` は同じ対象を前後で対応させ、変化量を比較する。
`repeated_did d post y` は独立な 4 セルで、`post` は前が 0、後が 1。
`d` は前後を通じた群の所属。いずれも `did_result` の推定値は処置群の変化量から
対照群の変化量を引いた値。`did_test` は Welch–Satterthwaite の自由度の
両側検定で、標準誤差が 0 の場合は検定と区間を求められない。
平行トレンドの根拠は別途必要。集団単位の割り当てや段階的な導入は扱わない。
`std::stats::methods` の `TreatmentAnalysis` で列・行列からも呼び出せる。
