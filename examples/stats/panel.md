# 個体や時点をまたぐ観測

## パネルデータの固定効果　`std::stats::panel`

[不均衡パネルの実行例](panel.yu)では各行に個体 ID、時点 ID、説明変数、応答を対応させる。
ID は任意の整数でよく、欠けている組み合わせや同じ組み合わせの反復があってもよい。
時間差は計算しない。文字データの群なら `factor` の `codes` を使える。
`PanelAnalysis` のメソッドは `std::stats::methods` から導入する。

```yulang
use std::stats::methods::*

my ids = [2,2,2,2,2,3,3,3,4,4,4,4]
my t = [1,2,3,4,5,1,3,4,2,3,4,5]
my x = [[0],[1],[2],[3],[5],[0],[3],[1],[1],[3],[2],[0]]
my y = [0,4,3,5,4,8,10,1,1,1,0,3]
my m = x.two_way_fixed_effects ids t y
say m.summary
say (m.entities, m.entity_effects)
say (m.periods, m.time_effects)
say: m.predict_panel [3] [2] [[2]]
say: m.cluster_table 0.95 ids
```

`fixed_effects ids rows y` は個体ごとの切片、`two_way_fixed_effects ids periods rows y` は
個体と時点の加法的な効果を取り除いて共通の傾きを推定する。切片列は加えない。
`panel_model` が返す `coefficients` は傾きのみ、`fitted` は固定効果を含む。
`CoefficientModel`、`FittedValues`、`LikelihoodFit` を実装し、正規誤差の情報量規準では
固定効果のランク、傾きと分散をすべて数える。

### 変換と識別

- `factor_ids` は空でない整数列を初出順の `levels`、各行の `codes`、各群の `sizes` と
  先頭行 `first` に分ける。`match_ids reference queries` は最初に一致する添字を返し、
  未知の ID は −1 とする。
- `demean ids xs` と `within_rows ids rows` は個体の平均を取り除く。
  `two_way_demean ids periods xs` と `two_way_within ids periods rows` は個体と時点を同時に調整する。
  個体の平均を取り除いた時点効果の方程式を前処理付き共役勾配法で解く。
  不均衡な場合には個体と時点の平均を順に一度ずつ引くだけでは両方の平均が 0 にならない。
- 個体と時点を頂点、各観測を辺とする二部グラフの連結成分数を C とすると、
  `absorbed` は個体数 + 時点数 − C。時点効果の観測数による加重和を成分ごとに 0 とする。
  `df` は行数から `absorbed` と傾きの数を引いた値である。固定効果に吸収された列や
  変換後のランク落ち、射影の反復が収束しない場合を拒否する。
- `predict_fixed ids model rows` は一方向、`predict_panel ids periods model rows` は二方向の予測。
  既知の個体と時点が同じ連結成分に属すれば、観測のなかった組でも予測できる。
  未知の ID と異なる成分をまたぐ組は効果の基準を特定できないため拒否する。

```yulang
use std::stats::panel::*

my groups = [101,101,101,505,505,505]
my x = [[0],[1],[2],[2],[3],[4]]
my y = [2,4,5,9,12,13]
my m = fixed_effects groups x y
say: demean groups y
say: predict_fixed [101,505] m [[1.5],[3.5]]
say: poolability_test m x
```

### 検定と共分散

- `panel_vcov` は等分散を仮定した傾きの共分散、`panel_hc0` は変換後の計画行列と
  全モデルの残差から得たサンドイッチ推定量、`panel_hc1` はそれに n/df を掛けたもの。
  `poolability_test model rows` は同じ説明変数、共通の切片だけの回帰と F 検定で比較する。
- `panel_cluster ids model` は指定した整数 ID で各行の寄与をまとめ、
  群数を G として G/(G−1) × (n−1)/df で補正する。`panel_two_way_cluster first second model`
  は 2 系統のクラスタ共分散を足し、組に対する共分散を引く。各項で別々に補正する。
- `panel_cluster_table level ids model` と `panel_two_way_table level first second model` は
  補正後の標準誤差で t 区間を作る。自由度は群数から 1 を引いた値で、二方向では小さい方を使う。
  少数の群では近似に注意する。二方向の共分散推定値は半正定値とは限らず、
  対角が正でないときに係数表を求めると停止する。
