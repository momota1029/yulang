# 統計モデル・表データ・YuMark の検査（2026-12-22）

[利用ガイド](../../examples/stats/README.md)の拡張を `9b064ce6ea` の上で検査した。
統計ライブラリは `f79a1a1ca7`、Wasm の入力指定を追加した照合器は `916c7d9b43` を参照。
前回の[統合検査と公開版](2026-12-22-statistics-integration.md)とは
対象の版が異なる。この記録はローカルの CLI、Wasm、ブラウザの結果を扱う。

## どこから試すか

| 作業 | 入口 | 照合の例 |
| --- | --- | --- |
| 各列を選び、欠測を除いて別の表で予測する | [モデル行列](../../examples/stats/model_data.md)、[整数と試行数](../../examples/stats/responses.md)、[カテゴリ応答](../../examples/stats/categorical.md) | `ToothGrowth` の交互作用、列の並べ替え、学習時だけの水準、除外した行への復元、確率の列順 |
| 欠測が異なる列や重みの付いた観測をまとめる | [列の組ごとの集計](../../examples/stats/preparation.md#列の組ごとに欠測を除く)、[分散の分母](../../examples/stats/covariance.md) | `airquality` で [R の cor](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/cor.html)、`mtcars` で [cov.wt](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/cov.wt.html)、[NumPy の cov](https://numpy.org/doc/stable/reference/generated/numpy.cov.html) と整数回の反復 |
| 観測時間や分布に応じた回帰 | [一般化線形モデル](../../examples/stats/glm.md)、[分布の推定](../../examples/stats/fitting.md) | [R の glm](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/glm.html)、[MASS の glm.nb](https://stat.ethz.ch/R-manual/R-devel/library/MASS/html/glm.nb.html)、尤度の微分を独立に計算した解 |
| 推定した曲線や係数を調べる | [スプライン](../../examples/stats/splines.md)、[非線形最小二乗](../../examples/stats/nonlinear.md)、[ロバスト回帰と分位点回帰](../../examples/stats/robust_regression.md)、[モデルの検定](../../examples/stats/model_tests.md) | R の [ns](https://stat.ethz.ch/R-manual/R-devel/library/splines/html/ns.html) と [nls](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/nls.html)、statsmodels と scikit-learn |
| 群・対比・反復測定を比較する | [分散分析](../../examples/stats/anova.md)、[多重比較](../../examples/stats/comparisons.md)、[ランダム切片と傾き](../../examples/stats/random_coefficients.md) | [SciPy の tukey_hsd](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.tukey_hsd.html)、`Orthodont` で [nlme の lme](https://stat.ethz.ch/R-manual/R-devel/library/nlme/html/lme.html) と MixedLM |
| 時系列を推定し予測する | [定常性](../../examples/stats/stationarity.md)、[ARIMA](../../examples/stats/arima.md)、[状態空間モデル](../../examples/stats/kalman.md) | statsmodels の [ADF](https://www.statsmodels.org/stable/generated/statsmodels.tsa.stattools.adfuller.html) と [KPSS](https://www.statsmodels.org/stable/generated/statsmodels.tsa.stattools.kpss.html)、[R の arima](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/arima.html) の条件付き平方和、欠測を挟んだ平滑化 |
| 事後分布と連鎖を調べる | [ベイズ線形回帰](../../examples/stats/bayes_lm.md)、[MCMC](../../examples/stats/mcmc.md) | 一括更新と分割更新、乱数状態からの再開、ArviZ の [R-hat](https://python.arviz.org/projects/stats/en/stable/api/generated/arviz_stats.rhat.html) と [ESS](https://python.arviz.org/projects/stats/en/stable/api/generated/arviz_stats.ess.html) |
| 処置効果やパネルを扱う | [重み付けと差の差](../../examples/stats/causal.md)、[操作変数](../../examples/stats/iv.md)、[固定効果](../../examples/stats/panel.md) | [statsmodels の TreatmentEffect](https://www.statsmodels.org/stable/generated/statsmodels.treatment.treatment_effects.TreatmentEffect.html)、linearmodels の [IV](https://bashtage.github.io/linearmodels/iv/mathematical-formula.html) と [PanelOLS](https://bashtage.github.io/linearmodels/panel/panel/linearmodels.panel.model.PanelOLS.html) |
| 関数を渡して計算する | [微分と最適化](../../examples/stats/optimize.md)、[積分と期待値](../../examples/stats/integration.md) | 解析的な導関数、[R の optim](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/optim.html)、[SciPy の quad](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.quad.html) |
| 報告用の図を作る | [図の数値](../../examples/stats/plot_data.md)、[YuMark 原稿](../../examples/yumark_statistics/README.md) | `cars`、`PlantGrowth`、`LakeHuron`。数値、出力する図の構造、紙面を別々に検査 |

実装は [Yulang の統計モジュール](../../lib/std/stats/) と [YuMark の描画](../../lib/std/mark/stats.yu) に置いた。
Rust では組み込みモジュールの登録と回帰検査を追加した。Python と R は比較用にだけ使う。
`CoefficientModel` と `FittedValues` は係数表と観測値・当てはめ値の取り出し、
`LikelihoodFit` は情報量規準、`Predictor` と `Forecaster` は行の予測と時系列の予測を担う。
利用可能な操作は各モデルの型で異なる。[自作モデルの例](../../examples/stats/design.md)も参照。

## 端の値と欠測

- `integer_column_at` は十進の仮数と指数から整数として割り切れるかを調べる。
  `9007199254740993` の ID はそのまま保持し、`1.00000000000000001` や `-1e-400` は整数として拒む。
  `count_column_at` の件数は 0 以上 2⁵³ 以下。回帰に渡す試行数は 1 以上 2⁵³ 以下、観測時間は正の有限値。
- `exposure_frame`、`trial_frame`、`label_frame` では、説明変数と応答に必要な列の欠測を
  一緒に除いてから水準を決める。除外される行に壊れた数値があっても停止する。
  交互作用を含む 2×2 の表では、セルの合計から直接求めた平均・単位時間当たりの件数・成功確率と照合した。
  別の表では、同じ列名が違う順に現れても学習時の対比を使い、新しい観測時間で予測した。
- 順序回帰で度数が `[4683929878908585,4323269375832405,1]` のとき、
  先頭 2 項の相対度数の和が丸めで 1 になった。初期閾値は累積人数と残り人数を整数で保持し、
  小さい側の確率から求める。左右を反転した例も含め、ロジットとプロビットの閾値と 3 確率を
  絶対許容差 0、相対許容差 10⁻¹¹ で調べた。集計表の総人数は 2⁵³ 以下に限る。
- スチューデント化範囲の自由度 1、確率 0.9999 では、数値ライブラリ間で分位点に差があった。
  [比較コード](../../tools/stats/check_comparisons.py)では 2 群を t 分布から、3 群を別の角度積分から求めた。
  打ち切りと補間を使うので、さらに極端な裾まで同じ誤差を保証しない。
- ファイル入出力と `std::stats::methods` の両方を開いた場合の型の衝突は、
  補助回帰の平方和を計算する関数の引数に `list float` を明記して解消した。
  [最小の再現例](../../crates/yu-core/tests/script_stats/model_tests.rs)を残し、`iris.yu` でも検査した。
- [欠測を除いた相関](../../tools/stats/check_pairs.py)では各組の共通の行を選んだ後に順位を付けた。
  153 日分の `airquality` のほか、定数列、同順位、観測数 0 と 1、共分散が 0 の例を調べた。
  `present` で推定できなかった組と 0 を区別する。
- 重み `[1e300,1e-300]`、観測値 `[0.0,1e300]` の重み付き平均と母分散は
  正規化で小さい重みが消えると両方とも 0 になった。現在は約 10⁻³⁰⁰ と 1。
  [重みの比較](../../tools/stats/check_weights.py)では指数 −300 から 300 の値で 500 組を作った。
  Python の `Fraction` で入力の浮動小数点値を有理数に戻し、行の組ごとの差を使って分散・共分散を求めた。
  平均も含め、`float` への変換がオーバーフローしない 1,731 件を照合した。
  この検査の相対許容差は 2×10⁻⁹、絶対許容差は `4 * math.ulp(0.0)`。

## CLI と比較コード

リポジトリのルートで実行する。`out` は検査専用のビルド先。以下のコマンドでは既定の `target` も使える。

```sh
out="${CARGO_TARGET_DIR:-target}"
cargo build --locked --release -p yu-core --features syntax --bin yulang
cli="$out/release/yulang"
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
"$cli" run examples/stats/fit.yu
python3 -B tools/stats/normal_coefficients.py --check
python3 -B tools/stats/compare.py "$cli" --r-packages --statsmodels --grid --sklearn --mpmath --arviz --linearmodels
ruff check --no-cache tools/stats
ruff format --no-cache --check --line-length 100 tools/stats
```

- `lib/std/stats.yu` と `lib/std/stats/` を合わせた 80 ファイルに `lib/std/mark/stats.yu` を加え、計 81 ファイルを
  [ビルドの登録表](../../crates/yu-core/build/mark_sources.rs)と
  [実行時の登録表](../../crates/yu-core/src/effect/nominal/syntax/prelude.rs)に照合した。
- 統計の公開関数は 1,104 個。ほかに値 `empty_moments`、74 role、59 構造体がある。
  型の中のメソッドと再公開をこの関数数に含めない。ガイドにある 76 モジュールから
  1,105 個の値を同時に別名に束縛し、`mean` と `median` の結果を確かめた。ガイドの 130 例も実行した。
  `std::stats::methods` で提供するメソッド 800 種の表示が関数での計算と一致した。
- 数値の照合 12,686 件が通過した。[比較プログラム](../../tools/stats/compare.py)は出力の形と要素を比較する。
  配列全体を 1 件と数える。既定は絶対許容差 2×10⁻¹²、相対許容差 2×10⁻¹⁰。
  近似検定や裾の確率などでは各比較に個別の許容差を使う。
- `fit.yu` で RMSE 1 と正解率 0.75 を確認した。`iris.yu`、`airquality.yu` では
  R が出力した CSV を読んだ。さらに [CSV の回帰検査](../../tools/stats/check_responses.py)では
  `UCBAdmissions` の二項回帰と `InsectSprays` のポアソン回帰について、
  係数、当てはめ値、逸脱度、対数尤度、二項回帰の再予測を比べた。
  全 113 成分を 9 件として数えた。
- [White 検定の照合](../../tools/stats/check_model_tests.py)で statsmodels が
  `SingularMatrixWarning` を出した。0 と 1 の列を含む例では、その列と二乗した列が一致する。
  補助回帰の列の重複を含めて検定統計量と p 値を比較した。

Python 3.14.4、NumPy 2.5.5、SciPy 1.18.1、pandas 3.1.2、scikit-learn 1.10.0、
statsmodels 0.15.0、mpmath 1.4.1、arviz-stats 1.4.0、linearmodels 7.1、Ruff 0.17.8 を使用。
R 4.5.2 の環境に MASS 7.3-65、nnet 7.3-20、nlme 3.1-168、Matrix 1.7-4、
nortest 1.0-4、boot 1.3-32、survival 3.8-6、cluster 2.1.8.2 を用意した。

## ビルドと Rust の回帰検査

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo build --locked -p yu-core --features syntax --bin yulang
cargo test --locked --release -p yu-core --features syntax --lib \
    bundled_mark_trees_match_standard_parse -- --test-threads=1
cargo test --locked --release -p yu-core --features syntax \
    --test script_stats --test script_arrays --test script_methods --test script_modules \
    --test script_text --test script_lists --test editor --test editor_members -- --test-threads=3
cargo test --locked --release -p yu-playground -- --test-threads=2
```

Rust 1.100.1 を使用。整形、依存関係、ワークスペースの型検査が通過した。
回帰検査は `script_stats` 238 件、ほかの 7 組 208 件、組み込みの構文木の照合 1 件、
Playground 10 件の計 457 件が通過した。デバッグ版とリリース版で
`iris.yu`、`responses.yu`、`pairs.yu`、`weights.yu`、全公開値の束縛と
メソッド照合の末尾 4 組の標準出力を照合し、すべて一致した。
ワークスペース全体のテストは実行していない。

## Playground と YuMark

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/stats-web" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web"
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
python3 -B tools/stats/check_figures.py "$out/release/yulang" \
    --math-pdf "$out/release/examples/math_pdf"
sh web/playground/scripts/build-preview.sh --no-precompile
```

- wasm-bindgen 0.2.130 と Node.js 26.14.0 を使用。
  外部ファイルを使わない 55 本を [Wasm の検査](../../tools/stats/compare-wasm.mjs)で実行し、
  `run` と、新たな VM で実行する `rerun` の標準出力を CLI と照合した。
- ガイド 130 例、メソッドの照合 67 組、公開値の一括検査 1 本でも同じ検査を行った。
  数値検査で生成したプログラムのうち、ファイルを読まない 804 本（異なるソース 802 本）も照合した。
- ファイルを読む `airquality.yu`、`iris.yu`、`fit.yu` と、`UCBAdmissions` と `InsectSprays` を
  読む比較用の入力は、この検査では読み込み部分だけを置き換えて CSV の内容を `delimited` に直接渡した。
  この 4 本も元のファイルを読んだ CLI、置き換え後の CLI、Wasm の初回・再実行の標準出力が一致した。
  Wasm のホストはファイルを読まない。以上、計 1,061 回分の入力で標準出力の差はなかった。
- ビルド先に分けて置いた Playground のコピーで `tsc --noEmit`、`vite build` を実行。
  Chromium 159.0.8154.58 と Playwright Core 1.66.0 で日本語の画面を開き、上の 55 本について
  Worker の標準出力と CLI の一致、評価値を加えた表示の一致を確認した。6 本には `()` 以外の評価値があった。
  `model_data`、`responses`、`comparisons`、`categorical` はボタンから再実行し、表示が変わらないことも調べた。
  件数の欄を `2.0`、`2.00000000000000001`、`3.0` の順に編集し、中央だけ整数でないというエラーになった。
  ページの例外は 0 件。
- `std::mark::stats` の 25 関数と同名メソッドで、図の寸法と描画命令列が一致した。
  [3 本の原稿](../../examples/yumark_statistics/README.md)はそれぞれ 1 ページ、SVG は各 3 図。
  `cars` の紙面を再度画像にして [収録した見本](../../examples/yumark_statistics/stopping.png)と照合した。
  オフライン版の YuMark プレビューでも 3 本を開き、PDF を書き出した。各 PDF に題名と図 1 から 3 があり、
  3 本とも CLI の PDF とバイト単位で一致した。PDF の読み取りには pypdf 7.4.2 を使用した。

### 補完と関数引数の注意点

Wasm の `Playground.members` にドット直後のバイト位置を渡した。`std::stats::methods` を開き、
`my xs = [1.0,2.0]` に続く `xs.` では `pvariance` が候補に出て `mean` が出ない。
`poisson_glm` の結果の `coefficients` と `exposure_frame` の結果の `indices` も
試した入力では候補に出なかった。最後まで書いた呼び出しは成功した。

次の入力は統計モジュールを開かずに候補の違いを再現する。
`struct meter` の 2 行を除くと `value` が候補に入り、戻すと消える。
どちらも `xs.value` は `1.5` を返す。補完の実装は今回変更していない。

```yulang
role Sample 'a:
    our a.value = 1.5
impl Sample 'a
struct meter {raw: int} with:
    our m.value = m.raw
my xs = [1.0,2.0]
xs.
```

[列の組ごとに下限を設ける例](../../examples/stats/pairs.yu)で `builtin::length x` を `x.nobs` に置き換えると、
`cols.pairwise_statistic at_least_four` の関数引数で `InconsistentTypes` になった。
`x.nobs` を使う場合は次の形で元の例と出力が一致した。

```yulang
my at_least_four (x: list float) (y: list float) =
    if x.nobs < 4: nil
    else: just: x.pearson y
my selected = cols.pairwise_statistic: \x y -> at_least_four x y
```

## 実行器の比較

[前回の比較手順](2026-12-22-cps-stats.md)に合わせた。`inputs` には未作成のディレクトリを使う。

```sh
cargo build --locked --release -p yu-core --features cps-experiment --example cps_compare
inputs="$out/stats-inputs"
python3 -B notes/verification/2026-12-22-cps-stats.py collect "$inputs"
ulimit -s 65536
"$out/release/examples/cps_compare" --coverage examples/stats/*.yu \
    "$inputs"/guide/*.yu "$inputs"/batches/*.yu "$inputs/exports.yu"
```

前回の手順にある保存用スクリプトを使い、`compare.py` には `--arviz --linearmodels` も指定した。
数値比較で `run` に標準入力から渡したプログラムを 805 本保存した。
`--coverage` の引数には 400 本と 405 本に分けて渡した。ファイル名の連番は 0 始まりの 4 桁とした。

| 入力 | レジスタ | Script | 選択前の拒否 | 不一致 |
| --- | ---: | ---: | ---: | ---: |
| 作例 58 本、ガイド 130 例、メソッド 67 組、全公開値 1 本 | 256 | 0 | 0 | 0 |
| 数値比較 | 804 | 1 | 0 | 0 |

Script を選んだ 1 本は [分散分析の照合](../../tools/stats/check_anova.py)の `fixed_effects` にある
線形仮説、逐次・偏平方和、入れ子の比較を含む入力（`n0060.yu`）。選択の理由は調べていない。
`--coverage` はプレビュー用ホストで従来の Script と通常選択の出力やエラーを比較する。
ファイル入出力の要求で停止する場合も含む。入出力を伴う解析の成功は別途 CLI で確認した。

Wasm に同じ入力を渡すには、上で作成した `inputs` と保存先 `YU_INPUTS` を使う。
次の例では、ファイルを読む入力を除いて検査する。

```bash
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web" \
    "$inputs"/guide/*.yu "$inputs"/batches/*.yu "$inputs/exports.yu"
files=()
for src in "$YU_INPUTS"/*.yu; do
    if grep -qF 'std::io::file::read_text' "$src"; then continue; fi
    files+=("$src")
done
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web" "${files[@]}"
```

## Lean で扱った範囲

`lean/` で `lake build --wfail`（2,690 ジョブ）、`lake env lean --trust=0 Audit.lean` と
[Lean CI の実行例](../../.github/workflows/lean.yml) 24 本が通過した。Lean 4.35.0 を使用。
`#print axioms Yulang.Statistics…` の全 387 件を宣言名ごとに監査結果と照合した。
追加した 246 件のうち 2 件は公理への依存がなく、残りの依存は
`propext`、`Classical.choice`、`Quot.sound` の範囲内にある。

- [行選択と対比](../../lean/Yulang/StatisticsModelData.lean)、
  [整数の割り切れ方と観測行の対応](../../lean/Yulang/StatisticsResponses.lean)、
  [ラベルの復元と順序](../../lean/Yulang/StatisticsLabels.lean)は入力列や変換の条件を明示した。
- [欠測のある組](../../lean/Yulang/StatisticsPairs.lean)では共通の行と対称な統計量の反映、
  [重み](../../lean/Yulang/StatisticsWeights.lean)では桁の取り出し、補正の分母、重みや値の尺度を変えたときの等式を扱う。
- [順序モデル](../../lean/Yulang/StatisticsCategorical.lean)では閾値ごとの残り人数と小さい側の範囲、
  [多重比較](../../lean/Yulang/StatisticsComparisons.lean)では対比と区間の端点などを扱う。
- [GLM](../../lean/Yulang/StatisticsGlm.lean)、[ランダム係数](../../lean/Yulang/StatisticsRandomCoefficients.lean)、
  [時系列](../../lean/Yulang/StatisticsArima.lean)、[標本抽出](../../lean/Yulang/StatisticsMcmc.lean)、
  [因果推論](../../lean/Yulang/StatisticsCausal.lean)、[数値積分](../../lean/Yulang/StatisticsQuadrature.lean)も
  個別の等式や条件付きの関係に限る。Yulang から Rust までの対応全体、浮動小数点演算の全域での誤差、
  最適化の収束や検定の分布を証明したものではない。

## 重み付き集計で整数を使う条件

[重み付きの分散](../../lib/std/stats/weights.yu)は、有限な `float` を 2⁻¹⁰⁷⁴ の
整数倍として扱い、合計と積の差を求めてから比を取る。各値から取り出す仮数の長さは最大 53 ビット。
行数を n、列数を p として、整数演算の回数は単列で O(n)、行列で O(np²)。
行列では変換した列と重み付きの列を再利用し、O(np + p²) 個の値を保持する。
演算当たりの費用は整数のビット数にも依存する。

既存の `weighted_mean` と `weighted_pvariance` を常に整数で集計するかを決めるため、
WSL2 x86_64 の同じホストで、変更前のリリース版（`4162af3fc5` 時点の集計）と
整数で集計する試作を同じ CLI で比較した。両方の標準入力に `use std::stats::*` と
同一の試作を置いた。試作は今の `weights.yu` と同じ整数の積と分母を使い、平均にも
`weighted_column` 相当の列を作って `total` を使った。以下の入力で、試作を呼ぶときだけ
末尾 2 行の `weighted_` を `wide_` に置き換えた。

```yulang
my ids = (0..<2000).fold [] (\a i -> a+[i])
my x = ids.map: \i -> 2.0 + builtin::int_mod(13*i,997)/998.0
my w = ids.map: \i -> 1.0 + builtin::int_mod(173*i,71)/72.0
say: weighted_mean w x
say: weighted_pvariance w x
```

Python から `subprocess.run([cli, 'run'], input=text, text=True, capture_output=True, timeout=60)`
の前後を `time.perf_counter()` で測った。起動と変換の時間を含む。
比較元、試作の順で 1 回ずつ準備し、以降は順を交互に変えて 3 組を測定した。
計 8 回、呼び出しの合計は約 2.08 秒。どちらも平均 2.4974684430287817、母分散 0.08353841260984908 だった。

| 2,000 行の平均と母分散 | 中央値 | 範囲 |
| --- | ---: | ---: |
| 比較元 | 189.6 ms | 181.5–191.1 ms |
| 常に整数で集計する試作 | 345.4 ms | 318.2–361.3 ms |

この入力で全件を整数に変換する費用が明瞭だったため、[既存の 2 関数](../../lib/std/stats.yu)は
正の重みの最小値を最大値で割った値が 2⁻²⁶ 未満のときに整数で集計する。
平均ではさらに、相殺が大きい場合、非正規数の大きさの入力、積和が有限でない場合も切り替える。
表は方式を選ぶための試作の結果であり、条件分岐を入れた最終版の速度は測っていない。

## 手法の適用範囲

混合モデルでは正規誤差と一つのグループ分けを扱う。一般化線形混合モデルや複数の交差した群は対象外。
ARIMA は非季節の条件付き推定で、状態空間モデルの観測は各時点で 1 変量。
HMC の刻み幅とステップ数は呼び出し側が指定する。
因果効果の解釈には、交絡、重なり、平行トレンドや操作変数の妥当性など、手法に応じた前提の検討が要る。
比較した機能はガイドにある範囲であり、R や Python の全オプションとの互換性は調べていない。

## 記法を後で相談するためのメモ

ここでは表の列番号、整数 ID、関数引数、既存のメソッドで処理した。
統計式を文字列として解釈する処理はない。見出しやカテゴリのラベルはデータとして扱う。
既存の呼び出しとの互換性のために、`coxph_ties` や `robust_vcov` などの文字列を取る関数は残した。
`coxph_breslow`、`hc3_vcov` などの関数名で計算法を指定できる。

以下は検討材料で、言語仕様に関する決定を含まない。

- 学習時に決まるカテゴリの順序・対比・変換を、予測時にどこまで明示して受け渡すか。
- 交互作用を含むとき、元の列、展開した係数、検定をまとめる単位をどう区別するか。
- 件数、試行数、観測時間の役割と、欠測を除いた後の行番号を、呼び出し時にどう読み取れるようにするか。
