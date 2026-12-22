# 事後標本と連鎖の診断

## Metropolis 法と Hamiltonian Monte Carlo　`std::stats::mcmc`

[相関のある 2 変量の例](mcmc.yu)。
パラメータは実数のリスト。対数密度は正規化定数を省いた関数でよい。
`metropolis seed warmup draws scales target initial` は各座標に独立の正規変数を
足す対称ランダムウォーク。`scales` は提案の標準偏差で、全要素を正とする。

```yulang
use std::stats::mcmc::*

my target(x: list float) = -0.5*x[0]*x[0]
my a = metropolis 113 20 80 [1.5] target [2]
my b = metropolis a.seed 0 40 [1.5] target a.final_state
say a.summary
say: posterior_summary 0.9 (a.samples+b.samples)
say: shortest_interval 0.9 ((a.trace 0)+(b.trace 0))
```

`mcmc_chain` の `samples` は行が標本、列が座標。棄却時には直前の状態を残す。
`log_values` は各行での対数密度。`chain_trace j chain` または `chain.trace j`
で 0 始まりの 1 列を得る。`warmup` 回を捨てた後の `accepted`、`acceptance` と、
捨てる前の `warmup_accepted` を別に記録する。`initial` 自体は標本に数えない。
`seed` と `final_state` を引き継ぎ、同じ関数と設定で `warmup` を 0 にすると再開できる。
`posterior_summary level samples`（`chain.posterior level`）は列ごとの平均、標本標準偏差、
中央値と等裾区間。`shortest_interval level xs` は指定割合以上を含む最短の連続区間を
返し、幅が同じなら左端を優先する。多峰性の分布では峰の間も含み得る。

```yulang
use std::stats::mcmc::*
use std::stats::vectors::*
use std::stats::methods::*

my law = multivariate_normal [0] [[1]]
my gradient(x: list float) = [-x[0]]
my a = law.hmc_law 17 30 100 0.25 6 gradient [1]
my b = law.hmc_law 47 30 100 0.25 6 gradient [-1]
say a.summary
say: [a.trace 0,b.trace 0].chain_diagnostics
```

`hmc seed warmup draws step steps target gradient initial` は質量行列を単位行列とし、
運動量を毎回引き直す。`gradient` は対数密度の勾配。`leapfrog step steps gradient x p` は
位置と運動量を更新する 1 軌道分の関数。対数密度が負の無限大なら提案を棄却できるが、
HMC の軌道上の位置と勾配は有限でなければならない。制約を変数変換で扱う場合は
対数密度と勾配の両方にヤコビアンの調整を含める。
エネルギーが 1000 を超えて増えた提案と非有限のエネルギー差は棄却し、
`divergences`、`warmup_divergences` に分けて記録する。刻み幅や質量の自動調整は行わない。
`metropolis_law`、`hmc_law` は `target` の位置に `VectorLaw` の値を受け取る。
`std::stats::methods` の `PosteriorSampling` では、関数版は初期値、分布版は分布を
レシーバにできる。

### 1 座標ごとの診断

`chain_diagnostics chains` に同じ長さの複数の連鎖を並べる。行が連鎖、列が反復。
`split_rhat` は各行を前半と後半に分ける。`rhat` は平均順位を正規得点に変換した
結果と、中央値からの絶対偏差について同じ計算をした結果の大きい方を返す。
奇数長の中央の 1 点は二分時に除く。R-hat は 2 行以上、各行 4 点以上が必要。
連鎖内分散が 0 で比が定義できないときは停止する。

`mean_ess` は平均、`bulk_ess` は順位に基づく有効標本数。
`quantile_ess p chains` は全標本の p 分位点以下を示す指示変数を使い、
`tail_ess` は 5% と 95% の小さい方を返す。各行 10 点以上が必要。
`mcse_mean` は全点での標本標準偏差を平均の有効標本数の平方根で割る。
これらの例は計算手順の確認用。短い連鎖や単一の指標だけから収束は判断できない。
