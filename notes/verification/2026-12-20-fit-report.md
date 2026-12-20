# 例 22 の信頼区間、数値誤差、稀な陽性の検証

2026-12-20。[例 22](../../examples/22_variable_fit.yu) の `2458729cbb` を対象とする。
通常の計算は Yulang 内の binary64 で行う。`--report` で係数と評価の詳細を出し、
`--firth` でロジスティック回帰の推定法だけを切り替える。
[入力と実行例](../../examples/README.md#係数の信頼区間と-p-値を調べる)も参照。

## 何を保証できるか

| 出力 | 対象 | 条件・限界 |
| --- | --- | --- |
| 係数の 95% 信頼区間 | 標本を取り直したときの区間推定の被覆率 | 重回帰は正しい線形モデルと独立・等分散の正規誤差、通常のロジスティック回帰は大標本近似。各係数を個別に扱う |
| 正解率の 95% 区間 | 固定した分類器の正解確率 | 訓練から独立な同一分布の独立評価行、固定した閾値 0.5。グループ分割では省略 |
| 外部検証の誤差上限 | 与えた十進データ上の数式の値と Yulang の出力の差 | 検査した入力と項目に限る。測定誤差、標本誤差、将来の予測性能を含まない |

### 係数

訓練行数を n、切片を含む列数を p とする。重回帰の QR で連続値の応答も最後のピボットに
加え、残差ノルムを対角に残す。自由度は ν = n − p、残差標準誤差は残差ノルムを √ν で
割った値である。ν ≤ 0 または残差ノルムが応答ノルムの 10⁻¹² 倍以下のときは検定を省く。
後者は数値上の停止基準である。通常のロジスティック回帰は最終係数でもう一度
重み付き QR を行い、分散パラメータを 1 とする。
[R の線形模型](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/summary.lm.html)と
[一般化線形模型](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/summary.glm.html)の係数表を参照。

中心化した設計の因子 R に対し、Rᵀu = c を前進代入で解く。元の切片には
c = (1, −原点の各説明変数)、傾きには対応する単位ベクトルを用いる。
標準誤差は ‖u‖ に重回帰では残差標準誤差、ロジスティック回帰では 1 を掛けた値になる。
係数を標準誤差で割り、重回帰では t 分布、通常のロジスティック回帰では標準正規分布で
両側 p 値を計算する。区間は係数 ± 97.5% 分位点 × 標準誤差で求める。
ロジスティック回帰の係数は対数オッズの尺度である。多重比較、患者内の相関、欠損による
選択の偏りを調整していない。前処理とモデル選択の影響も別に検討する必要がある。

t 分布の正の側で u² = ν log(1 + t²/ν)、v = u²/ν とおくと、変換後の密度は
exp(−u²/2) √(v/(1−exp(−v))) に比例する。正規分布では平方根の項を 1 とする。
正の裾の積分を正の半分全体の積分で割り、1 からの差で小さい確率を失うのを避ける。
開始点 a から幅 2 min(1, 4/a) の区間を 5 個取り、各区間で 16 点の Gauss–Legendre
求積を行う。a = 0 では幅 2 とする。節点と重みは NumPy の `leggauss(16)` から得た。
t 分位点は [1, 13] の 48 回の二分で近似する。求積と打ち切りに全域での保証はない。

### 外部の区間計算

[検証プログラム](2026-12-20-fit-intervals.py) は
[Arb](https://python-flint.readthedocs.io/en/latest/arb.html) の中心と誤差半径で実数を囲う。
中心の精度を 256 ビットに設定し、元の十進入力と表示された値を文字列から直接読み込む。
小規模な完全データの 2 ファイル入力を対象に、訓練表全体をメモリに保持する。
グループ分割、欠損行の除外、Firth 補正、評価指標はこの区間検査の対象外である。

- 重回帰は XᵀX の逆行列、係数、残差を独立に計算する。
  [t 分布と正則化不完全ベータ関数の関係](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/TDist.html)
  から両側確率を囲う。絶対値が 10⁻²⁰ 未満の統計量 t では密度の上限 1/2 を用い、
  1 ± |t| で囲う。分位点は確率の区間が 0.05 のどちら側にあるか確定した場合だけ
  二分を続け、96 回後の両端を含む区間を使う。
- 通常のロジスティック回帰は表示した係数を出発点として、負の対数尤度の勾配 F の
  零点を囲う。点の反復 2 回で候補 m を選び、各座標の半径を 10⁻²⁸ とした箱 B について
  [Krawczyk 作用素](https://mathworld.wolfram.com/KrawczykOperator.html)の包含条件を検査する。
  C = F′(m)⁻¹ として、−CF(m) + (I − CF′(B))(B − m) の各成分の絶対値が
  すべて半径を下回ることを要求する。列が独立な設計で有限な係数のとき、情報行列は
  正定値で、存在を確認した零点は一意である。箱上の情報行列の逆行列を用いて標準誤差を囲う。
  正規分布の確率と分位点には相補誤差関数と逆誤差関数を使う。
- 係数、標準誤差、信頼区間の両端、統計量、数値表示した p 値について、
  |表示値 − 参照値| / (1 + |参照値|) の上限が 10⁻⁹ 未満であることを検査する。
  数値表示した p 値はさらに相対誤差 10⁻⁷ 未満を要求する。`<1e-280` の場合は
  参照値全体が閾値未満か検査する。判定できないときは失敗する。

[既存の合成表](2026-12-20-fit-stability.md)のうち通常推定が収束した 6 表と同梱表で
両モデルの計 48 係数を検査した。表には誤差の上限を上側に丸めて示す。

| 表 | 両モデルの係数の個数 | 尺度調整後の誤差上限 |
| --- | ---: | ---: |
| fit-train | 6 | 1.18 × 10⁻¹⁵ |
| clinical | 8 | 1.05 × 10⁻¹⁴ |
| year | 10 | 2.30 × 10⁻¹⁴ |
| molar | 6 | 5.35 × 10⁻¹⁴ |
| nanomolar | 6 | 7.16 × 10⁻¹⁴ |
| low-mol | 6 | 2.82 × 10⁻¹³ |
| low-nmol | 6 | 2.49 × 10⁻¹³ |

p 値のうち 40 件は数値表示、8 件は `<1e-280` だった。区間検査では両方を確認した。

## 稀な陽性、分離と予測の評価

`--firth` は [Firth 補正](https://cran.r-project.org/web/packages/logistf/logistf.pdf)を明示的に選ぶ。
情報行列の行列式の対数の半分を対数尤度に加える。
[調整したスコア](https://support.sas.com/documentation/onlinedoc/stat/141/logistic.pdf#page=88)
に必要な各行のレバレッジ h は、重み付き QR の因子に対して
c = √(π(1−π)) x と置いたときの ‖u‖² である。π を予測確率とし、y − π に
h(1/2 − π) を加えて更新する。罰則項の変化は各対角成分の新旧比の対数の和から求める。
罰則を含む損失が増えた場合は歩幅を半減する。縮小前のスコア変化の上界が 10⁻⁸ 未満で停止し、
32 通りの歩幅で受理できない場合や 100 回で収束しない場合は異常終了する。
補正後の区間と検定は未実装である。

評価は 0.01 刻みの 101 個の閾値を使う。各行の確率が達した最大の閾値の件数を一度だけ増やし、
高い側から累積する。0.5 の境界は既存の判定とそろえ、スコアが負なら陰性とする。
全予測のソートや保存は行わない。較正表では各区間での平均予測確率と実測陽性率を比べる。
[Brier スコア](https://scikit-learn.org/stable/modules/calibration.html) には確率の較正と識別の両方が影響する。
独立な評価行 m 件での正解率の区間は
[Hoeffding の不等式](https://www.cs.cornell.edu/~rafael/networks.pdf#page=182) から
半幅を 1.36/√m とし、[0, 1] に切り詰める。両側の確率上限は 2 exp(−2 × 1.36²) < 0.05 となる。
閾値を変えた後の正解率や全閾値を同時に覆う保証は含まない。

[検査プログラム](2026-12-20-fit-metrics.py) は、通常推定が 25 回で止まる rare の
訓練 4,000 行について、NumPy の密な QR の Q と SciPy の非線形方程式の求解を使った。
例 22 の Firth 補正は 15 回で収束し、係数の最大絶対差は約 1.4 × 10⁻⁹ だった。
保存と再読込みの出力が一致した。評価 1,000 行の Brier スコアは約 0.00385506 で、
101 閾値の件数と適合率・再現率、較正表の各数値を予測配列から直接集計した値と照合した。
この比較は Firth 補正の区間検証を含まない。

| rare の判定 | 予測陽性 | 真陽性 | 適合率 | 再現率 |
| --- | ---: | ---: | ---: | ---: |
| 全件陰性 | 0 | 0 | NA | 0 |
| 閾値 0.5 | 0 | 0 | NA | 0 |
| 閾値 0.05 | 63 | 4 | 4/63 | 1 |

上の表は同じ合成データ上での比較である。閾値 0.05 の推奨や未知データでの再現性を意味しない。
同じプログラムで正規分布と自由度 1、2、3、13、500、4,000、1 億の t 分布について
97.5% 分位点 8 件、両側確率 88 件を SciPy と照合した。確率の最大相対差は約 2.83 × 10⁻¹¹。
自由度 1 億の検査は分布の計算だけを対象とし、1 億行の学習は行っていない。

## 再現

リポジトリのルートで実行する。検証環境は Python 3.14、python-flint 0.9.0、
NumPy 2.3.5、SciPy 1.18.1。外部検証用の依存だけを別環境に入れてもよい。
最初の区間検査は同梱の表と python-flint だけで実行できる。
`--files train.csv test.csv` を付けると任意の通常の 2 ファイル入力を検査できる。
計算途中で逆行列や分位点を囲えない場合、有限な推定値を確認できない場合、
推論が NA になる場合も検証は成功しない。

```sh
cargo build --locked --release -p yu-core --features syntax --lib --bin yulang
release=${CARGO_TARGET_DIR:-target}/release
export OPENBLAS_NUM_THREADS=1
python3 -B notes/verification/2026-12-20-fit-intervals.py "$release/yulang" --details
python3 -B notes/verification/2026-12-20-fit-intervals.py "$release/yulang" --synthetic --details
python3 -B notes/verification/2026-12-20-fit-metrics.py "$release/yulang"
python3 -B notes/verification/2026-12-20-group-holdout.py "$release/yulang"
python3 -B notes/verification/2026-12-20-fit-stability.py "$release/yulang"
python3 -B tools/script-time/phases.py "$release" --cpu 8 --check
cargo test --locked -p yu-core --features syntax --lib -- word_tests::rotation:: word_tests::scale:: --test-threads=2
cargo test --locked --release -p yu-core --features syntax --no-fail-fast \
    --test script_file_chunks --test script_float_rows --test script_arrays -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

[回帰検査](../../crates/yu-core/tests/script_file_chunks/fit_report.rs) は元の切片の分散、
最終係数での重み、評価行を変えた場合の推定結果、完全分離、自由度 1、残差 0、
空の分母、グループ分割時の出力を含む。単体 8 件、結合 59 件と、整形・依存・
ワークスペースの検査が通った。既存の 16,000 行の分割検査と合成表の照合、
区間計測器の短いバッチの検査も通った。

[FitReport](../../lean/Yulang/FitReport.lean) の `contrast` は随伴性と三角系の解を仮定した
二次形式の等式で、公理依存はない。`residual` は正規化と消去を仮定した 1 回の回転の
二乗和、`threshold` は整数の閾値別累積件数の漸化式である。両者の依存は
`propext`、`Classical.choice`、`Quot.sound`。Lean のビルドと公理監査、
[Lean CI](../../.github/workflows/lean.yml) の実行例 24 件はローカルで通った。
スクリプトと Lean の対応、推定の収束、分布や被覆率、Arb の実装は証明していない。
薬学の実データ、反復測定の補正、速度とピークメモリは今回未検証である。
