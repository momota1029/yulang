# 再標本化の設計と区間推定

[実行例](resampling.yu) ・ [統計ガイド](README.md)

## ブートストラップの結果から区間を選ぶ　`std::stats::resampling`

```yulang
use std::stats::*
use std::stats::methods::*

my x = [0,2,7,10,12,14,21,24]
my y = [3,2,4,2,11,4,23,14]
my delta a b = mean a - mean b
my fit = x.bootstrap_pairs_fit 14 125 delta y
say fit.summary
say (fit.nobs,fit.observation 0)
say (fit.percentile 0.95,fit.bca 0.95)
```

同じ人の前後の測定のように行同士が対応する場合、`bootstrap_pairs_fit seed n f x y` は
対応を保ったまま復元抽出し、統計量 `f x y` を計算する。単一標本なら `bootstrap_fit seed n f x`。
反復数 n は 2 以上。実行例の小さい反復数は仕組みを確かめるための設定。
裾の分位点を推定するときは反復数を増やし、初期値を変えたときの変動も確認する。

`bootstrap_result` は元の推定値 `estimate`、反復ごとの値 `values`、各行を 1 回ずつ
除いた推定値 `jack`、続きの乱数状態 `seed` を保持する。統計量は 1 行除いた標本でも
定義できるものを使う。`.summary` は推定値・反復数・偏り・補正推定値・標準誤差。
`.stderr` は反復値の標本標準偏差。`std::stats::methods` を開くと `Observations` を通じて
`.nobs`、`.observation i`、`.stream_summary` も使える。

| 結果からの呼び方 | 同じ計算に使える関数 |
| --- | --- |
| `fit.summary` | `bootstrap_summary estimate values` |
| `fit.percentile level` | `std::stats::sample` の `percentile_interval level values` |
| `fit.basic level` | 同じく `basic_interval level estimate values` |
| `fit.normal_interval level` | `normal_bootstrap_interval level estimate values`。推定値から偏りを引いて正規近似する |
| `fit.adjustment` | `bca_adjustment estimate values jack`。正規分位点 z0 と加速係数を返す |
| `fit.bca level` | `bca_interval level estimate values jack`。偏りと加速係数から分位点を選ぶ |

BCa では反復値が推定値と等しいときに 0.5 件分を下側の件数に加える。
全反復値が推定値より小さいか大きい場合、除外推定値が一定の場合、または補正式の
分母が正でない場合は停止する。区間ごとの計算なので、ほかの区間は独立に使える。
`studentized_interval level estimate se values errors` には元の標準誤差 se と、
反復値に対応した標準誤差の列 errors を渡す。いずれの標準誤差も正とする。

`jackknife_pairs f x y` は対応を保って 1 行ずつ除き、`values`、`stderr`、`bias` を返す。
反復値だけ必要なら `std::stats::sample` の `bootstrap`、`bootstrap_pairs` を使うと、
各行の除外と再計算を省ける。

### 標本の引き方

```yulang
use std::stats::*
use std::stats::methods::*

my x = [5,6,7,12,18,13,9,7]
my group = ["A","A","B","A","B","B","B","A"]
my stratified = x.stratified_bootstrap 42 50 group mean
my moving = x.block_bootstrap 42 50 3 mean
say: stratified.values.percentile_interval 0.9
say: moving.values.percentile_interval 0.9
say: x.block_indices 42 3 true
```

いずれも `{seed, values}` を返す。重み・層名の列は入力と同じ長さで渡す。

- `bootstrap_two seed n f x y` は独立な 2 群を元と同じ標本数ずつ復元抽出する。
  2 群の大きさは異なってもよい。
- `weighted_resample seed size weights xs` は非負の重みに比例して size 個を復元抽出する。
  `weighted_bootstrap seed n weights f xs` は元と同じ標本数で統計量を n 回求める。
- `stratified_bootstrap seed n strata f xs` は文字列の層内から復元抽出する。
  層の初出順で乱数を消費し、各層の元の行位置に戻してから f を呼ぶ。
- `block_bootstrap seed n width f xs` は時系列の連続した width 個を単位に復元抽出する。
  `circular_bootstrap` では末尾を越えた部分を先頭から取る。いずれも幅は 1 以上、系列長以下。
  最後のブロックは元の長さで打ち切る。`block_indices seed width size wrap` は 1 回の行番号を
  返す。wrap が true のとき循環する。複数の列に同じ行番号を適用できる。

### 並べ替え検定

```yulang
use std::stats::*
use std::stats::methods::*

my delta a b = mean a - mean b
my groups = [1,2,3].exact_permutation 10 delta [5,8]
say (groups.allocations,groups.p_value,groups.p_doubled)
say: [1,2,3].exact_swaps 8 delta [5,8,6]
```

`exact_permutation limit f x y` は独立な 2 群の大きさを保って所属を変える。
群内の行順に依存しない統計量を使う。`exact_swaps limit f x y` は各対を入れ替えるか
どうかを全通り調べる。必要な配置数は前者が二項係数、後者が 2 の行数乗。
指定した limit を超えると、統計量の列挙を始める前に停止する。同じ値がある場合も
行を区別して数える。

`p_less` と `p_greater` は同順位を含む片側確率。`p_value` は 0 を中心に絶対値を比較し、
`p_doubled` は小さい片側確率を 2 倍して上限を 1 とする。上の独立 2 群の例では全 10 配置に
対してそれぞれ 0.1 と 0.2。比較では観測統計量の絶対値の 2e-14 倍を許容する。

乱数を使う `permutation_swaps seed n f x y` と `std::stats::sample` の
`permutation_test`、`permutation_association` では、絶対値で観測以上だった件数にも
反復数にも 1 を加えて確率を求める。いずれも `Resampling` のメソッドで利用できる。
