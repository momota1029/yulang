# 目的関数を自分で書く

[90 試行中 23 回の成功をプロビットモデルで表す例](optimize.yu)では、切片を三つの方法で求める。
確率を観測比率に一致させる方程式、区間上での負の対数尤度の最小化、制約のない最小化を比較できる。
解析したい関数をそのまま引数に渡す。メソッドを使う場合は `std::stats::methods` を導入する。

## 数値微分とデルタ法　`std::stats::calculus`

係数と共分散行列から、係数の比とその標準誤差を概算する。
この例では勾配が `[-0.75,0.5]` となり、非対角の共分散も標準誤差に寄与する。

```yulang
use std::stats::methods::*

my ratio b = b[1]/b[0]
my both b = [ratio b,b[0]+b[1]]
my x = [2.0,3.0]
my cov = [[0.04,0.01],[0.01,0.09]]
say: x.gradient_at ratio
say: x.delta_method 0.95 ratio cov
say: x.delta_covariance both cov
```

- `derivative_at f x` はスカラー関数の一階導関数を返す。`gradient_at` と `hessian_at` は
  ベクトルから実数を返す関数に使う。`jacobian_at` は出力成分を行、入力成分を列とする。
- `derivative_step`、`gradient_step`、`jacobian_step`、`hessian_step` は相対刻みを先頭に取る。
  各成分の刻みはその絶対値と 1 の大きい方に相対刻みを掛けた値で、既定は 1/1024、
  二階は 1/256。中心差分と半分の刻みの中心差分をリチャードソン補外で合わせる。
  摂動を加えた点でも定義され、十分滑らかな関数を使う。丸めや桁落ちが気になるときは刻みを変えて比較する。
- `delta_method level f x cov` は推定値、勾配、一次近似の標準誤差と両側正規近似区間を返す。
  `delta_covariance f x cov` はベクトル変換の推定値、ヤコビ行列 `J` と `J cov Jᵀ` を返す。
  `cov` には `x` と同じ成分順の半正定値行列を渡す。形と対称性、対角成分を検査する。
  分母が 0 に近い比や勾配が 0 に近い変換では一次近似が不適切な場合がある。
- 対応する role は `NumericalDifferentiation`。評価点をレシーバにできる。

## 求根と最適化　`std::stats::optimize`

```yulang
use std::stats::optimize::*

my cost x = (x[0]-1.0)*(x[0]-1.0)+2.0*x[1]*x[1]
my gradient x = [2.0*(x[0]-1.0),4.0*x[1]]
my joint x = (cost x,gradient x)
say: bfgs_joint 80 1.0e-8 joint [2.0,-3.0]
say: bfgs_numeric 80 1.0e-8 cost [2.0,-3.0]
```

- `uniroot f lower upper` は両端で異符号の連続関数の根を割線と二分法で求める。
  端点が零点でもよい。`solve_root limit tolerance f lower upper` で反復上限と許容幅を指定する。
- `minimize_scalar` と `maximize_scalar` は単峰を仮定する黄金分割探索。両端も評価する。
  `golden_minimize limit tolerance f lower upper` で最小化の設定を変えられる。
  区間探索の既定は 128 回、許容幅は `1e-12` に「1 ＋ 中点の絶対値」を掛けた値。
  `lower` と `upper` は最後の探索区間である。目的関数値が丸めで同じになると、点の精度は区間幅に届かない。
- `bfgs limit tolerance cost gradient start` は実数ベクトルで表したパラメータを動かす。
  `bfgs_joint` は目的関数値と勾配の組を一度に計算する。`bfgs_numeric` は数値勾配を使う。
  `NumericalOptimization` のメソッドでは区間の下端、または初期ベクトルがレシーバになる。
- `point`（求根では `root`）、`value`、`iterations` と `converged` を確認する。
  BFGS は勾配の絶対値の最大値 `gradient_norm` で停止を判定する。反復上限や直線探索の失敗では
  収束を報告しない。停留点が最小点かどうかは別途調べる。`inverse_hessian` は探索用の近似値であり、
  観測情報量による推論には解でヘッセ行列を計算し直す。境界のある未知量は変換してから最適化する。
