# ガンマ・ベータ分布が狭い範囲に集中するとき（2026-12-22）

形状を標本から推定する試作で、`a = 1920000002021205.5`、
`b = 480000000505301.375`、`x = 0.8` の `dbeta` が 39824784.39757623、
`pbeta` が `stats: beta fraction did not converge` になった。
元の密度の対数と数値積分からはそれぞれ約 48860251.216009855 と 0.49999999809814344 を得た。
通常の対数密度の差では、有効桁の大半が相殺で失われる。

[ガンマ](https://dlmf.nist.gov/8.12)・[ベータ](https://dlmf.nist.gov/8.18)
の大きいパラメータでの挙動を参照。
[実装](../../lib/std/stats/concentrated.yu)では、ガンマの形状またはベータの両方の形状が
10⁶ 以上なら中心からの変位を幅の単位で測り、対数密度を線形項の相殺後に評価する。
幅はガンマで √a/rate、ベータで √(pq/(a+b))。p と q は a と b の比率。
小さい側の裾へ向かって [Gauss–Legendre の求積](https://dlmf.nist.gov/3.5)を
12 点ずつ最大 16 区間まで行い、分位点は対数確率で Newton 反復する。
節点と重みは mpmath で `mp.dps = 60` として `gauss_quadrature(12, "legendre")` の正側を
binary64 に丸めた。幅の 42 倍を超える点の小さい方の裾と、64 倍を超える点の密度は 0 に切る。

- [StatisticsConcentrated.lean](../../lean/Yulang/StatisticsConcentrated.lean) で積の分解、
  中心からの変位、二次項の係数、余り、求積の対称性の 6 件を
  `lake build --wfail Yulang.StatisticsConcentrated` と個別の `lake env lean --trust=0` で検査。
  依存公理は `propext`、`Classical.choice`、`Quot.sound`。
  浮動小数点演算、収束、誤差限界や Rust との対応は未証明。
- [高精度照合](../../tools/stats/check_concentrated.py)の `integrated` が 231 件。
  mpmath 1.4.1 で 65 桁を使い、入力の binary64 値から元の密度を評価して
  独立に片側積分した。標準偏差の −35 倍から +28 倍まで、相対許容差 3×10⁻¹¹、
  絶対許容差 0。`concentrated_quantiles` が SciPy の分位点・ベータの反射対称性で 36 件。
  `special_functions` と `boundaries` の 21 件を含め 288 件が通過。
- `cargo test --locked -p yu-core --features syntax --test script_stats concentrated:: -- --test-threads=2`
  で 2 件通過。最小正数の確率からの往復と、最大有限値に近い入力を含む。
  ガンマ分布で積の上位部分同士だけがあふれ、`pgamma MAX x x` と `pgamma MAX x y` が
  どちらも 1 になった。ここで y = 2⁵¹²、x はその直前の浮動小数点数、xy は厳密に MAX。
  積が大きいときも 2⁴⁰ で縮小してから丸め残差を求めると、それぞれ 0 と約 0.5 を得る。

形状が片方だけ大きいベータ分布にはこの切り替えを適用しない。
中心付近で分位点同士の差が倍精度の刻みより小さくなる場合もある。

## メソッドを同時に開く場合

独立に `use std::stats::dist::*` で通った後、`use std::stats::methods::*` を加えると
`beta_z` に `InconsistentTypes` が出た。`.factor` はカテゴリ変換用の既定メソッド名でもある。
内部レコードの欄を `rescaling`、`scaled_a`、`scaled_b` に分け、縮尺と形状を区別した。

さらに `ContinuousLaw` を実装する自作型の `pub m.cdf x = pbeta m.u m.v x` が
`Unsupported(OperatorChain)` になった。通常領域を担当する二つの補助関数に
引数の `float` を明記するとこの例と `beta_prior`、`gamma_prior` の呼び出しが通った。
コンパイラの挙動は変更していない。上記の `concentrated::` に既定メソッドと
両方の事前分布を同時に使う回帰を 1 件追加し、3 件通過。
