# 欠損を含む表、主成分、近傍をつなぐ検査

最終検査の基点は `fe4861a2f5`。当初は `77bbd42242` で検査した。
入力には合成した数値、地点と時刻のラベル、整数区間を使った。
[統計関数の選択](../../examples/stats/covariance.md)、
[表の読み書き](../../examples/bioc/files.md)、
[作図原稿](../../examples/yumark_statistics/pcatools_groups.yu)、
[近傍探索](../../examples/bioc/neighbors.md)、
[連長圧縮](../../examples/bioc/vectors.md)に実行例がある。

## 実行環境と準備

共有先でリストの束縛処理が変わったため、12 件の変更を載せ直した。
`git range-diff` で全パッチの一致を確認した。載せ直した `352d346991` のツリーは
`8f7e0c8f3f8735a053eef3e48c7ac569220f8fc3`。
`git merge-tree --write-tree` で得たツリーと一致した。
各項目の旧コミットと同じ統計ライブラリを含むコミットの対応を示す。

| 検査対象 | 載せ直す前 | `fe4861a2f5` 以降 |
| --- | --- | --- |
| 重み、欠損、作図、入出力 | `33e0d1ee85` | `f8d03eaada` |
| 近傍、グラフ、連長圧縮 | `452f5bbc5a` | `1ae8a0b0b9` |
| k-d 木 | `0185336200` | `e0c29e6b41` |
| 欠損を含む地点の照合 | `cbc6ad3ec9` | `352d346991` |

リポジトリのルートから Bash で実行する。通常版と JIT 版は同じ出力先で
ビルドし、別々の名前で保存する。`checks` には検査用の空のディレクトリを使う。

```sh
export YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=${CARGO_TARGET_DIR:-target}
checks=$(mktemp -d)
cli="$checks/yulang"
inputs="$checks/yu"
cargo build --locked --release -p yu-core --features syntax,pdf --lib --bin yulang --example math_pdf
cp "$out/release/yulang" "$cli"
```

以下は各項目の検査を再現するためのコマンドである。実際にはパッケージごとに
R と Python の環境を分け、依存関係を用意した後、Cargo の検査をオフラインで行った。
`--rscript` を持つ比較器では対応する環境の `Rscript` を選べる。

## 値と欠損の照合

`33e0d1ee85` の release CLI で照合した。R 4.5.3、matrixStats 1.6.0、
MatrixGenerics 1.22.0、Python 3.14.4 を使った。以降に加わった近傍探索、グラフ、
連長圧縮の検査は後述する。

| 対象 | 確認した範囲 |
| --- | --- |
| [重み付き中央値](2026-12-23-weighted-median.md) | R と 3,978 通りの並べ替え、73,367 個の添字が一致。中央値と未補正 MAD 23,868 件、行・列の中央値と補正した MAD 8,820 件を照合 |
| [行と列](../../tools/bioc/compare_summaries.py) | 密・遅延・疎行列の 5,676 セル、欠損を別に除いて求めた 9,108 セル、長い軸の分位点 168 件 |
| [観測位置](../../tools/bioc/compare_missing.py) | MatrixGenerics の集計 480 件、Python による選択と置き換えなど 84 件、R の順位・集計・推定結果 642 項目、学習時の値で補った後の射影 12 件 |
| [系列](../../tools/bioc/compare_series.py) | 累積値・差分・度数・グループ集計 390 件、圧縮列の差分 66 件 |
| [行列の変換](../../tools/bioc/compare_sources.py) | BiocSingular 1.26.1 等と SVD 23 件、予測を含む PCA 21 件。圧縮列の選択、結合、行列積、46 種の集計、Matrix Market も別に照合 |
| [ファイル入力](../../tools/bioc/compare_files.py) | 分割幅、寸法、成分数、単位、同値を変えた検査。`--shapes` を含む 139 件 |
| [一般統計](../../tools/stats/compare.py) | R と追加パッケージ、scikit-learn、mpmath、statsmodels、ArviZ、linearmodels、格子状の入力を含む 12,760 件。statsmodels の特異行列に対する警告が 1 件出た |

`weighted_median_with` は境界の選び方を関数で渡す。従来の補間と `_r` の動作を保った。
検査は有限な非負の重みを対象とする。集計可能な値が足りない軸を残すには
[観測数と有効性を返す関数](../../examples/bioc/missing.md)を使う。

## HDF5

[専用コマンド](../../tools/bioc/yu-hdf5/Cargo.toml)の既定のビルドと、既存の
HDF5 1.14.6 にリンクしたビルドで、各 2 件の単体検査と 4 件のコマンド検査が通った。
既定のビルドでは Clippy も実行した。標準ライブラリと別にビルドする。
ネイティブ版の変換に Python は不要で、[照合](../../tools/bioc/compare_hdf5.py)に
Python、NumPy 2.5.5、h5py 3.16.0、HDF5Array 1.38.0、rhdf5 2.54.1 を使った。

- ネイティブ版と Python 版の双方で、密な長方形 36 通りと疎な長方形 120 通りを照合した。
  転置、空の軸、列の分割、CSR から CSC への交換、負のゼロ、64 KiB をまたぐ ID、
  不正な入力、途中の失敗、出力先が既にある場合を含む。
- ネイティブ版では gzip 圧縮された数値型 11 種と、2⁵³ を超える疎行列の添字も照合した。
  R と NumPy のそれぞれで PCA 得点と射影を比較した。
- `--allow-missing` は密行列で欠損位置を保つ。R の `NA_real_` と NaN は同じ空欄になる。
  [変換の制限](../../examples/bioc/hdf5.md)も参照。
  Yulang との受け渡しには CSV、TSV または Matrix Market を使う。
  Wasm で HDF5 を直接開く機能は含めていない。

```sh
manifest=tools/bioc/yu-hdf5/Cargo.toml
cargo fmt --manifest-path "$manifest" --check
cargo clippy --locked --manifest-path "$manifest" --all-targets -- -D warnings
cargo test --locked --manifest-path "$manifest"
cargo build --locked --release --manifest-path "$manifest" --target-dir "$checks/hdf5"
python3 -B tools/bioc/compare_hdf5.py "$cli" --r --native "$checks/hdf5/release/yu-hdf5"
python3 -B tools/bioc/compare_hdf5.py "$cli" --r
```

既存の HDF5 を使う検査では `HDF5_DIR` と共有ライブラリの探索先を設定し、
`cargo test` に `--no-default-features` を加えた。

[欠損のある地点の照合](../../examples/bioc/files/nearest_sites.yu)を加えた
`cbc6ad3ec9` で、両変換器を `--r` 付きの比較器で再検査した。
列順を変えた表と余分な列、観測のない地点、引用符と改行を含む ID を使った。
学習用の平均で補い、主成分の平面で最も近い基準点までの距離を求め、
HDF5 に書き戻した結果を NumPy の SVD と全点の距離で照合した。
[手引きの R の例](../../examples/bioc/hdf5.md#r-から結果を読む)も
両変換器で実行し、`prcomp` と `predict` による距離との一致を確認した。

## 得点、近傍、グラフ、連長圧縮

- `452f5bbc5a` で PCAtools 2.22.4 と通常の PCA、疎行列の分割読み出し、特徴量ファイルからの
  PCA を各 19 件照合した。軸の向き、並べ替え後の射影、注釈、成分の選択、直交性を含む。
  SummarizedExperiment、SingleCellExperiment、MultiAssayExperiment の選択、結合と対応表も照合した。
- [連長圧縮](../../tools/bioc/compare_runs.py)の 2,803 項目を S4Vectors 0.48.1 と R、
  [整数区間](../../tools/bioc/compare_intervals.py)の 120 組を点集合と照合した。
  圧縮したまま測定値、ラベル、真偽値をそろえる。2⁵³ を超える位置は整数で扱う。
- [作図](../../tools/stats/check_figures.py)は一般統計 25 件と PCA 12 件で、関数とメソッドの
  寸法と描画命令が一致した。6 原稿について PDF 計 8 ページの表題、図番号、ページ数と
  HTML の SVG 計 21 図を検査した。3 地点 × 3 時間帯 × 2 回の測定例で、2 成分の
  累積寄与率 81.6%、色と記号、対角の積み上げ、補正後の p 値の印を調べた。
- [近傍探索](../../tools/bioc/compare_neighbors.py)は BiocNeighbors 2.6.0 の
  `ExhaustiveParam` に対し、全探索で 147 項目と相互近傍 242 組、k-d 木で 105 項目と
  170 組を照合した。添字は 0 起点に直し、相互近傍は組で並べ替えて比較した。
  同距離の入力では二乗距離を使って全件を整列した結果と 21,281 個の添字が一致した。
  座標が重なる点、ゼロベクトル、分割面との距離が上限に等しい場合を含む 60 通りの
  探索で、木と全探索が同じ結果を返した。
- [近傍グラフ](../../tools/bioc/compare_graphs.py)は bluster 1.22.0 の 50 グラフ、
  隣接行列の 7,065 要素を比較した。重みは順位、共通点数、Jaccard 係数。
  大きな入力では、各行が隣り合う 1 点だけを選ぶ 32,768 行に対して、
  仮想メモリ上限 2.25 GiB の CLI で非ゼロ 32,768 件、端の重み 2 と非隣接点の 0 を確認した。

[数値照合の既定値](../../tools/bioc/compare.py)は浮動小数の相対誤差 `2e-10`、
絶対誤差 `2e-12`。整数と真偽値は直接比較し、近似分解などは各比較器の判定を使った。
公開名の[対応表](../../tools/bioc/check_exports.py)は PCAtools の 13 名、
MatrixGenerics の 76 名を調べる。すべてのオプション、データ型、エラーでの互換性は検査していない。

## 探索方法を選ぶための計測

2 次元の基準点 512 件を一様乱数で固定し、各行に対する上位 8 件を求めた。
[計測器](../../tools/script-time/neighbors.py)はソースの読込みとコンパイルを先に済ませ、
各回で新しい VM を使う。入力配列の構築、索引作成、全行の検索、出力、Python で
全候補を並べて得た 4,096 個の添字との照合を含む。候補を 1 件ずつ渡す最初の実装で
全探索の時間が延びたため、探索側から集計側に連続する区間を渡し、
距離の検査を各距離関数で一度行う形に変えた。

Linux x86_64、WSL2、Core i7-12700 の論理 CPU 8、rustc 1.100.1、
`syntax,pdf` の release、Python 3.14.4。各実装で予熱 1 回、先行順を交替して 3 組を測った。
下表は中央値と最小値から最大値までの範囲。単位はミリ秒。

| 実装 | 変更前の全探索 | 同じ版の全探索 | 同じ版の k-d 木 |
| --- | ---: | ---: | ---: |
| 候補ごとに渡した試作 | 1,355.832（1,342.426–1,375.049） | 1,508.560（1,505.757–1,515.299） | 190.012（189.784–190.439） |
| 区間を渡す `0185336200` | 3,125.067（1,849.573–4,187.242） | 1,864.457（1,800.441–1,962.362） | 234.113（232.990–237.033） |

`0185336200` の全探索と木の中央値の比は 7.96 倍だった。比較元の全探索には大きな
ばらつきがあり、変更前後で全探索が速くなったかは判断できない。
計測は 2 回、各回 Python の集計器 1 プロセスと実行側 3 プロセス。
実行側を起動してからの経過時間は 12.388 秒と 20.083 秒。
いずれも同じ入力だけを測った。高次元での有利不利、ほかの言語との速度差、
入力規模に対する実測の増加率は評価していない。構築と探索の計算量は
[近傍探索の手引き](../../examples/bioc/neighbors.md#計算量と照合範囲)を参照。

```sh
git show 0e6362f3e0:lib/std/bioc/neighbors.yu > "$checks/previous.yu"
python3 -B tools/script-time/neighbors.py "$out/release" --cpu 8 --previous "$checks/previous.yu"
```

計測時は載せ直す前の処理系で、`0185336200` のツリーは
`8fa4614c5198c497076ea900b924a7aa502c7190` だった。
比較元の `c596c48734` と上の `0e6362f3e0` の `neighbors.yu` は同じ内容である。
載せ直した後の処理系では速度を再計測していない。
`--previous` は同じ処理系で古いモジュールをスクリプトの先頭に置いて実行する。
省略すれば現在の全探索と木だけを比較する。計測器のコンパイルには
`libyu_core.rlib` と対応する `mimalloc` が一つある release ビルドを使う。

## ガイド、処理系、作図の検査

通常の CLI と JIT を有効にした CLI、ローカルの Playground で同じ入力を使った。
ホストのファイルを要する検査は別に実行した。`--write-yu` で保存した入力に、
数値照合で生成したプログラムも含めた。

| 入口 | 内容 |
| --- | --- |
| [一般統計](../../tools/stats/check_guide.py) | 76 モジュール、公開値 1,116、型・role 134、実行例 133 本 |
| [一般統計のメソッド](../../tools/stats/check_methods.py) | 807 件で関数の出力と一致 |
| [Bioc と PCA の作図](../../tools/bioc/check_guide.py) | 26 モジュール、関数 523、型・role 51。公開名の検査を含む 71 本のうち 61 本はホスト非依存 |
| [Bioc のメソッド](../../tools/bioc/check_methods.py) | 573 件、異なる名前は 399。関数または小さな表から求めた結果と一致 |

```sh
python3 -B tools/bioc/check_exports.py
for t in check_guide check_methods compare compare_graphs compare_intervals compare_medians \
    compare_missing compare_neighbors compare_randomized compare_runs compare_series \
    compare_sources compare_sparse compare_summaries
do
    python3 -B "tools/bioc/$t.py" "$cli" --write-yu "$inputs/$t"
done
python3 -B tools/bioc/compare_files.py "$cli" --shapes
python3 -B tools/stats/check_guide.py "$cli" --write-yu "$inputs/stats_guide"
python3 -B tools/stats/check_methods.py "$cli" --write-yu "$inputs/stats_methods"
python3 -B tools/stats/compare.py "$cli" --r-packages --sklearn --mpmath \
    --statsmodels --arviz --linearmodels --grid
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
```

`0185336200` のライブラリで 546 本の標準出力が通常版、JIT 版、
Wasm の `run` と `rerun` で一致した。JIT 版では終了コードと標準エラーも比較した。
各関数の機械語実行の有無や、公開サイトの更新は検査していない。
Wasm は wasm-bindgen 0.2.130 と Node.js 26.14.0 を使用した。

```sh
cargo build --release --locked -p yu-core --features syntax,jit --bin yulang
cp "$out/release/yulang" "$checks/jit"
python3 -B - "$cli" "$checks/jit" "$inputs" <<'PY'
from pathlib import Path
import subprocess
import sys
files = sorted(Path(sys.argv[3]).glob("*/*.yu"))
assert files
for path in files:
    data = path.read_bytes()
    a, b = [subprocess.run([exe, "run"], input=data, capture_output=True,
                           check=True, timeout=125) for exe in sys.argv[1:3]]
    assert (a.stdout, a.stderr) == (b.stdout, b.stderr), path
print(len(files))
PY
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$checks/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg" "$inputs"/*/*.yu
```

### 共有先のリストの束縛処理を取り込んだ後の検査

`352d346991` の処理系で入力を作り直し、Bioc 345 本と一般統計 201 本がそれぞれ
載せ直す前に保存したプログラムとバイト単位で一致した。ガイド、メソッド、PCA、
近傍、連長圧縮、欠損、重み、ファイル形式、作図を再検査した。
一般統計の 12,760 件の照合も通った。

546 本すべてで通常版 CLI の終了コード、標準出力、標準エラーが載せ直しの前後で
一致した。載せ直した後の JIT 版と通常版でもこの 3 項目が一致した。
Wasm の初回実行と再実行も、546 本すべてでエラーがなく、標準出力が通常版と一致した。

[見出しとデータの並びをそろえる例](../../examples/bioc/files/nearest_sites.yu)について、
見出しだけの表、すべての測定が欠けた表、必要な列を欠く表、重複する ID も別途調べた。

[リスト引数](../../crates/yu-core/tests/fixtures/rest-list-parameter.yu)と
[入れ子の束縛](../../crates/yu-core/tests/fixtures/nested-list-bindings.yu)は、
通常版、JIT 版、Wasm で期待する標準出力になった。Wasm では
[Playground の検査](../../web/playground/scripts/check.mjs)にあるこの 2 例の
公開型と、受理しない 2 例で標準出力が空になることも調べた。

## 回帰検査と核

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --release --locked -p yu-core --features syntax,pdf \
    --test script_patterns --test script_rows --test cps_runtime -- \
    sole_rest_parameter nested_rest_binding ignored_rest_parameter --test-threads=2
cargo test --release --locked -p yu-core --features syntax,pdf \
    --test script_stats --test script_arrays --test script_nested_columns \
    --test script_file_chunks --test script_float_rows -- --test-threads=2
(
    cd lean
    lake build --wfail
    lake env lean --trust=0 Audit.lean
)
```

載せ直す前の Rust の 5 群は順に 394、29、33、57、7 件、計 520 件が成功した。
`83a2809c8c` で [コピー数検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)を
3 件追加した後は、397、29、33、57、7 件、計 523 件が通った。
256 行の入力を使い、k-d 木による検索、互いに組になる共有近傍、
数値と真偽値の連長圧縮の各例で、出力と VM の `copied_items < 8192` を確認した。
このカウンターは実行時間やメモリ全体の使用量を表すものではない。
これとは別に、リストの束縛に関する 3 群の検査も各 3 件、計 9 件が通った。
[連長圧縮の検査](../../crates/yu-core/tests/script_stats/bioc_vectors.rs)で確認する
実行結果の文字列には引用符が付く。ガイドの例は `say` による表示を検査する。
[Lean CI](../../.github/workflows/lean.yml) の実行例 24 本も通った。

[監査](../../lean/Audit.lean)に加えた 24 項目が使う公理は
`propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。
以下は各モジュールで扱った範囲である。

- [BiocSummaries](../../lean/Yulang/BiocSummaries.lean) と
  [BiocMissing](../../lean/Yulang/BiocMissing.lean) は中央値の境界、
  必要な観測数、疎行列のゼロの個数と順位。
- [BiocAlignment](../../lean/Yulang/BiocAlignment.lean) は得点に対応する印と
  累積値がしきい値に届く位置。
- [BiocExchange](../../lean/Yulang/BiocExchange.lean) と
  [BiocIntervals](../../lean/Yulang/BiocIntervals.lean) は欠損位置の往復、
  区間の共通部分と選択後の展開。
- [BiocNeighbors](../../lean/Yulang/BiocNeighbors.lean) は保持する上位の集合、
  整数座標上の分割面による下限、条件付きの枝刈り、相互近傍、
  共有近傍の個数と順位和の最小値。

構文から VM までの対応、浮動小数点の計算精度、HDF5 のバイト列、
外部パッケージ全体との同値性についての証明は含まない。

## 処理系で再現した制約

通常版、JIT 版、ローカルの Wasm の初回と再実行で、別に 16 例を調べた。
以下の診断を出す例は正常実行の 546 本に含めていない。

- `say: ["x"].fold (just 1) (\s x -> s)` は `Unsupported(MlArgument)`。
  [初期値と関数の引数に `opt int` を明記した例](2026-12-23-streaming-bioc.md#初期値の型を決める位置)
  でも再現し、空リストを畳み込む場合にも失敗する。
  空リストや組を**初期値**にする場合は通る。
  [fold の開始処理](../../crates/yu-core/src/effect/nominal/syntax/script/fold.rs#L74)と
  [状態の保存・更新](../../crates/yu-core/src/effect/nominal/syntax/script/registers.rs#L293)では、
  構成子を持つ値の保存に加えて、反復中に `nil` と `just` の間を移る場合の扱いも検討が必要になる。
- [局所関数名の 2 例](2026-12-23-bioc-summaries.md#局所関数名と初期値を分けた再現例)は
  `next` で `InconsistentTypes`、`step` で `[1]`。片方は `fold` を使わない。
- `sparsify [[1.0]]` と `pca_tools([[1.0,2.0],[3.0,5.0]])` の戻り値を直接
  `say` に渡すと `Unsupported(FieldTail)`。小さい圧縮列 `m` は `say: {value:m}` で表示できる。
  [表示仕様](../../spec/07-display.md)の無名 record の規則を名前付きの構造体全般には拡張していない。
- `my row = {values:[1.0],present:[true]}`、`my out = [row,row]` に続けて
  `say: out[0].values` とすると `InconsistentTypes`。要素を名前付きの構造体にした例は通った。
  [ファイル入力](../../lib/std/bioc/masked_files.yu)は値と真偽値の配列を持つ
  `masked_row` に各行を読み込む。
