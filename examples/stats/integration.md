# 曲線の面積と確率分布の期待値

## 数値積分　`std::stats::integration`

[実行例](integration.yu)は、時刻の間隔が一定でないデータから累積量を調べ、
関数を直接積分した結果と比較する。`std::stats::methods` の `NumericalIntegration` によって、
観測値の列、積分する関数、分布をそれぞれメソッドの受け手にできる。

```yulang
use std::stats::integration::*
use std::stats::methods::*

my time = [0,1,3,4,5,8]
my signal = time.map: \t -> t*t
say: trapezoid time signal
say: signal.cumulative_simpson time
my square x = x*x
say: square.integrate 0 8
```

- `trapezoid x y` と `cumulative_trapezoid x y` は台形則を使う。座標 `x` は入力順で、
  折り返した部分には負の幅が付く。`simpson x y` と `cumulative_simpson x y` は
  連続する 3 点を通る放物線を区間ごとに積分する。3 点以上では `x` を狭義単調にする。
  偶数個の標本で最後に残った区間は末尾 3 点を使う。
- いずれも有限で同じ長さの空でない列を受け取る。1 点だけなら積分値は 0、2 点なら台形則。
  累積値は先頭の 0 を含み、入力と同じ長さ。上の二乗曲線では最後の値が `512/3` になる。
  不等間隔の扱いは [SciPy の cumulative_simpson](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.cumulative_simpson.html) も参照。

### 関数の積分

```yulang
use std::stats::integration::*

my f x = 1.0/(1.0+x*x)
my area = integrate_real f
say area.abs_error
if area.converged:
    say area.value

my step x = if x < 1.0: 3.0 else: 0.5
say: integrate_breaks step [-1,1,4]
```

- `integrate f lo hi` は積分値 `value`、推定絶対誤差 `abs_error`、最終区間数 `intervals`、
  関数の評価回数 `evaluations` と停止条件の成否 `converged` を返す。
  有限で同じ端点なら関数を評価せず 0、逆向きなら符号を反転する。
  `integrate_positive f` は 0 から正の無限大、`integrate_real f` は実数全体を扱う。
  全実数では左右の裾を別々に細分する。主値積分は対象外。
- `quadrature limit atol rtol f lo hi` は区間数の上限と絶対・相対許容差を指定する。
  既定は 128 区間、許容差はいずれも `1e-10`。誤差の合計が `max(atol, rtol × |value|)`
  以下なら `converged` が真になる。上限は初期区間数以上、許容差は非負で一方を正にする。
  `integrate_breaks f cuts` は厳密に昇順の有限な端点列を受け取り、その両端の間を積分する。
  既知の不連続点や狭い山の両側を列に含めると、各区間を別々に評価できる。
- 区間ごとに Gauss 7 点と Kronrod 15 点の差と分布のばらつきから誤差を見積もる。
  大きな誤差の区間から二分する。評価点が山をすべて外すと誤差も過小評価し得る。
  `converged` は積分の存在や精度の保証にはならない。有限でない関数値は拒否する。
  [QUADPACK の 15 点則](https://netlib.org/quadpack/dqk15.f) と
  [R の integrate の注意点](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/integrate.html) を参照。

### 関数の期待値

```yulang
use std::stats::laws::*
use std::stats::methods::*

my measurement = normal 1234 0.1
my loss x = (x-1234.0)*(x-1234.0)
say: measurement.expected_value loss
say: measurement.truncated_expectation 1234 1234.2 loss
my orders = poisson 4
say: orders.truncated_count_expectation 1 8 (\k -> 1.0*k)
```

`expected_value f law` は連続分布の中央値を原点に移し、四分位範囲を単位として
密度と `f` の積を全実数で積分する。例の二乗損失の期待値は `0.01`。
`truncated_expectation lo hi f law` は指定区間に入ったときの条件付き期待値。
いずれも `integrate` と同じ形式で返る。台が有限ならその両端を指定すると効率がよい。

`truncated_count_expectation lo hi f law` は整数値の分布について **lo より大きく hi 以下**
の整数を順に足し、条件付き期待値を実数で返す。区間の確率が 0 なら条件付けはできない。
