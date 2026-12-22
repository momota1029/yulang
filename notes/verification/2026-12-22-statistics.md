# std::stats の数値照合と核での扱い

2026-12-22。基点は `4bafa014d4`。対象は [標準ライブラリ](../../lib/std/stats.yu)と
[統計解析の例・関数一覧](../../examples/stats/README.md)。[表データの分析計画](../plan/2026-12-20-data.md)
と[例 21 の検算](2026-12-20-streaming-fit.md)を、列や行列を直接渡せる関数に整理した。

## 実装と参照先

計算は Yulang のソース 20 ファイルで実装した。`pub use` を除いて公開関数 250 個と
分割集計の初期値 `empty_moments` がある。Rust での変更は
[構文木の組込み対象](../../crates/yu-core/build/mark_sources.rs)と
[読み込み時のモジュール名](../../crates/yu-core/src/effect/nominal/syntax/prelude.rs)への登録、
[回帰テスト](../../crates/yu-core/tests/script_stats.rs)。
実行時に Python、R や新しいネイティブ演算を必要としない。

- [Python statistics](https://docs.python.org/3/library/statistics.html)、
  [SciPy の統計関数](https://docs.scipy.org/doc/scipy/reference/stats.html)、
  [R の分布関数](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Distributions.html)
  を参照した。データを最後の引数に置き、複数の結果は名前付きレコードにする。
  標本分散と母分散、欠損のマスク、分布の上側と下側、信頼区間と予測区間を明示的に使い分ける。
- `special.yu` の対数ガンマ・不完全ガンマ・不完全ベータは NIST DLMF の
  [漸近展開](https://dlmf.nist.gov/5.11)、[級数](https://dlmf.nist.gov/8.7)、
  [連分数](https://dlmf.nist.gov/8.9)、[不完全ベータ関数](https://dlmf.nist.gov/8.17)
  を参照した。上側確率が小さいときの桁落ちを抑えるため、両方の側を計算する。
- 重回帰・重み付き回帰・一般化線形モデルで [§4b の `qr_update`](../../spec/04b-arrays.md) を使う。
  係数の標準誤差と予測区間には上三角行列の転置の連立方程式を使う。
  主成分分析は [片側 Jacobi 法の記述](https://www.netlib.org/utk/people/JackDongarra/PAPERS/svd-sirev-M111773R.pdf#page=37)
  を参照した。特異値の順序を揃え、主軸の符号の自由度を許して比較する。
- 時系列では [statsmodels の AutoReg](https://www.statsmodels.org/stable/generated/statsmodels.tsa.ar_model.AutoReg.html)
  の切片付き最小二乗、[偏自己相関](https://www.statsmodels.org/stable/generated/statsmodels.tsa.stattools.pacf.html)
  の `ldb` に条件を揃えた。
- 順位検定は[独立 2 標本の U](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.mannwhitneyu.html)
  と[対応のある差の順位和](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.wilcoxon.html)
  の統計量を区別した。正確検定は小標本での直接列挙と照合する。
  同順位のある 2 標本を同順位なしの正確分布に渡すことはできない。

## 核での扱い

[統合設計](../design/2026-12-15-unified-inference.md) §6 の解決済みの適用、クロージャ、
レコード、列、順序のある反復、添字更新を組み合わせる。統計専用の構文・型・評価規則は追加しない。
処理系との対応については同文書の §8 以降にある適用範囲に従う。
[SelectedRows](../../lean/Yulang/SelectedRows.lean) の選択と畳み込み、
[BlockQR](../../lean/Yulang/BlockQR.lean) の行の更新、
[FitReport.contrast](../../lean/Yulang/FitReport.lean) の転置による二次形式の計算を参照した。

[Statistics.lean](../../lean/Yulang/Statistics.lean) で次の主張を検査し、
[Audit.lean](../../lean/Audit.lean) で 9 定理の公理依存を出力した。

| 定理 | 量化した対象と結論 | 公理 |
| --- | --- | --- |
| `chunks` | 任意の純粋な更新と初期値で、部分列を順に畳む結果は平坦化した列の左畳み込みと等しい | `propext`、`Quot.sound` |
| `pairs` | 両方が存在する行を残し、射影した 2 列を zip すると残した組の列に戻る | `propext` |
| `gather` | 任意の 2 列を同じ添字列で引いて zip すると、組を同じ添字列で引いた結果になる | `propext` |
| `signCount` | 自然数の重み n 個から正の側に入れる部分集合を列挙すると、重複を含めて 2ⁿ 通りになる | `propext`、`Quot.sound` |
| `signStep` | 重み w を一つ加えたときの和 t の出現数は、前段階での和 t の出現数と、w ≤ t なら和 t−w の出現数の和 | `propext`、`Classical.choice`、`Quot.sound` |
| `center`、`interpolate` | 可換環上での原点を移した積和の展開と、二つの線形補間式の等価性 | 同上 |
| `merge` | 可換環で結合後の平均の移動量が重みの釣合いを満たすなら、両群の原点移動による平方和の増分を一つの交差項にまとめられる | 同上 |
| `bracket` | 両端の関数値が目標を挟むなら、中点で一方を置き換えた後もその関係が保たれる | なし |

`chunks` は更新の順序を保つ場合の主張で、別々に求めた浮動小数点の集計結果の結合順は扱わない。
`pairs` は Option で表した行を対象とする。実装のマスクとの対応、`signStep` と配列の逆順更新との対応、
単調性や数値計算の収束・丸め誤差・標本分布、ソースから VM までの対応全体は未証明。

## CLI での再現

Linux x86_64、Rust 1.100.1、Lean 4.35.0 で検査した。以下はリポジトリ直下で実行する。
検査では作業用の `CARGO_TARGET_DIR` を指定し、`CARGO_BUILD_JOBS=4`、
`CARGO_PROFILE_DEV_DEBUG=0` とした。再現手順では未指定なら `target` を使う。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang --release
bin="${CARGO_TARGET_DIR:-target}/release/yulang"
python -B tools/stats/check_guide.py "$bin"
python -B tools/stats/compare.py "$bin"
python -B tools/stats/compare.py "$bin" --r --statsmodels --grid
```

[案内の検査](../../tools/stats/check_guide.py)は Python 標準ライブラリだけで実行できる。
16 モジュールから 251 個の公開名を一つのスクリプトに読み込み、案内本文の 8 例を個別に実行した。
[外部比較](../../tools/stats/compare.py)には Python 3.14.4、NumPy 2.5.5、SciPy 1.18.1 を使用した。
`--r` は Rscript と R 4.5.2、`--statsmodels` は statsmodels 0.15.0 を併用した。
比較件数は配列や行列を一つの結果と数える。全オプションでの 2,947 件には基本の 876 件を含む。

| 対象 | 結果と条件 |
| --- | --- |
| 基本検査 | 876 件が一致。平均順位、経験分布、同じ添字での再標本化、標本と母集団の分母、重み付き回帰、主成分得点からの再構成、同時刻の打ち切りなどを含む |
| R・statsmodels を併用 | 合計 996 件。17 分布の密度・質量、下側・上側確率、分位点、回帰係数・区間、時系列、実データなど |
| `--grid` の連続分布 | t、ガンマ、ベータ、F で形状や自由度の 54 組。SciPy の分位点を評価点とし、有限で 10⁻²⁸⁰ より大きい密度・確率など 1,366 件を比較 |
| `--grid` の離散分布 | 5 分布の 13 組で台の境界、その前後、分位点など 585 件を比較 |
| 基本検査に含む正確検定 | 457 件。2 群への割り当てと符号の組み合わせを Python で直接列挙し、異なる統計量ごとの確率を検査。極端な裾は組合せの式でも照合 |

通常の許容差は絶対差 2×10⁻¹² に参照値の絶対値の 2×10⁻¹⁰ 倍を加えた値。
裾確率や分布の追加検査では絶対許容差を 0 にした。幾何分布の成功確率 1 では
失敗回数は必ず 0 になる。検査した SciPy 版の `geom.ppf` は `loc=-1` でこの場合に
−1 を返したため、同値な `nbinom(1,1)` を使った。R の `qgeom` でも 0 を確認した。
離散分位点の跳びでは近似の差で隣の整数になることがあり、奇数回の公平な二項試行の中央値は
対称性から求まる整数を直接検査する。重み 0 の行に大きな値を置いたとき、
その行を除いた分散と一致することも確認した。

[実データの例](../../examples/stats/airquality.yu)は `--r` で
[airquality](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/airquality.html) を
一時 CSV に書き出して評価する。153 行から欠損のある 42 行を除き、5〜8 月の 82 行で学習した。
評価用の 9 月 29 行で RMSE 18.2375297193、MAE 15.1058888652。
分割前後の件数、切片を含む 4 係数、両誤差、先頭の予測値・95% 予測区間が R と一致した。
[別ファイルでの予測](../../examples/stats/fit.yu)を含む 9 本すべてで CLI の `check` と `run` を実行した。

## 回帰検査

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo test --locked -p yu-core --features syntax --test script_stats \
  --test script_arrays --test script_modules --test script_text --test script_lists \
  --test editor --test editor_members -- --test-threads=2
cargo test --locked -p yu-core --features syntax --lib \
  bundled_mark_trees_match_standard_parse -- --test-threads=1
ruff check --no-cache tools/stats
ruff format --check --no-cache --line-length 100 tools/stats
```

上記はすべて成功。統計 16 件、既存の 6 テストバイナリ 194 件、組込み構文木と通常の構文解析の照合 1 件。
文字列列の期待値は [既存の文字列テスト](../../crates/yu-core/tests/script_text.rs)に合わせた。
`say` の出力では `[A, C]` となり、実行のルート値は `["A", "C"]` となる。
`lean/` では `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
[Lean CI](../../.github/workflows/lean.yml) にある `lake env lean --trust=0 --run` の 24 ファイルが成功した。

## Wasm

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release \
  -- -C link-arg=-z -C link-arg=stack-size=16777216
out="${CARGO_TARGET_DIR:-target}"
wasm-bindgen --target web --out-dir "$out/stats-web" \
  "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$out/release/yulang" "$out/stats-web"
```

wasm-bindgen 0.2.130 と Node.js 26.14.0 で[初回と再実行を照合](../../tools/stats/compare-wasm.mjs)。
ファイル入力のない 7 例はすべて `Playground.run`、`Playground.rerun` の標準出力が CLI と一致した。

## 検証していない範囲

- 全 Rust テスト、ブラウザの UI、公開環境、Windows、速度・メモリの比較は対象外。
  組込みの登録は読み込み候補と構文木の分だけ増える。入力表や行列をすべて保持する関数があり、
  [分割読込みの例](../../examples/21_streaming_fit.yu)と同じメモリ上限では動かない。
- すべての binary64 入力での誤差や収束、退化した計画行列、完全分離、同順位のあらゆる配置、
  乱数の品質や各検定の実データへの適合性は保証しない。正確検定でも返り値は浮動小数点で丸める。
- 他の処理系の API・既定値・例外・乱数列との互換性は対象外。比較した引数と前提は各例に記した。
