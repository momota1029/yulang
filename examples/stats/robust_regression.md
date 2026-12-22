# 外れ値と条件付き分位点

## ロバスト回帰・分位点回帰　`std::stats::robust_regression`

[同じ 12 点に異なる直線を当てはめる例](robust_regression.yu)では、最後の応答が大きい。
説明変数の行列に切片は含めない。`RobustRegression` のメソッドも使える。

```yulang
use std::stats::methods::*

my x = [[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11]]
my y = [2,3,7,7,12,13,11,17,18,19,20,91]
my m = x.huber_fit 100 y
my q = x.median_fit 60 y
say (x.lm y).coefficients
say (m.coefficients, m.weights[11])
say (q.coefficients, q.loss, q.gap)
```

最小二乗の傾きは約 4.49。Huber 回帰では最後の観測の重みが約 0.030 になり、傾きは約 1.99。
条件付き中央値の回帰の傾きは 2 になる。一般にはこれらの推定対象が異なる点に注意する。

### 大きな残差の影響を下げる

- `huber_fit limit rows y` の調整定数は 1.345、`bisquare_fit limit rows y` は 4.685。
  `huber_regression limit tuning rows y` と `bisquare_regression` で定数を変更できる。
  最小二乗解から反復し、残差の絶対値の中央値を標準正規の 75% 点で割った値を尺度とする。
  重みを変えた QR 分解で更新し、残差の変化の二乗平均平方根を尺度と比較する。
- `huber_weights cutoff errors` は閾値内で 1、外で絶対残差に反比例する。
  `bisquare_weights` は閾値以上で 0 になる。`huber_loss cutoff y fitted` は
  閾値まで残差の二乗の半分、それより外では直線になる損失の平均を返す。
- `robust_model` では `scale` が残差の尺度、`weights` が最終残差に対する重み。
  `vcov` と `stderr` はスコアとその導関数に基づく statsmodels の H1 に相当する近似。
  `CoefficientModel`、`FittedValues`、`Predictor` に対応する。
  尺度 0 や重み付け後のランク不足では推定を止める。特に Tukey の重みでは初期値で解が変わり得る。
  説明変数側の極端な観測についてはレバレッジも点検する。

### 条件付き分布の位置を選ぶ

- `quantile_fit limit level rows y` は `0 < level < 1` の条件付き分位点を線形に近似する。
  `median_fit` は 0.5。`pinball_loss level y fitted` は正の残差に `level`、
  負の残差の絶対値に `1 − level` を掛けた値の平均。中央値での値は平均絶対誤差の半分となる。
- `quantile_model` は `Predictor` と `FittedValues` に対応する。
  `loss` は訓練時、`score rows y` は指定したデータでの平均損失で、小さい方がよい。
  係数の標準誤差は計算しない。異なる分位点を別々に推定すると直線が交差する場合がある。
- `quantile_regression limit tolerance level rows y` で停止許容値を変更できる。既定は
  `1e-12`。正負の残差に分けた線形計画を主双対内点法で解く。`dual` の成分は
  `level − 1` から `level` の範囲。`feasibility` は尺度調整済み設計行列について
  `Xᵀ dual / n` の絶対値の最大、`gap` は元の応答単位に戻した 1 観測あたりの主双対目的値の差の絶対値。
  停止時には応答を中央値の周りで尺度調整し、相補性と丸めの影響も調べる。
  解が一意でないときは同じ最小損失を与える係数の組が複数ある。

いずれも `converged` と `iterations` を確認する。反復上限に達しても未収束の結果を利用者が識別できる。
