# 圧縮列の走査、注釈の照合、主成分と囲み線の検査

[対象を決めたときのメモ](../ideas/2026-12-26-bioc-coverage.md)の基点は `0286b8c897`。
以下はこの基点に行列・注釈・作図の変更を加え、共有先に取り込む前に検査した時点の記録。
測定値、地点のラベル、整数区間は検査用に作った。公開名、計算結果、作図を別々に調べた。

## どこまでを数えるか

| 対象 | 基点 | 今回 |
| --- | ---: | ---: |
| `std::bioc` とその下のモジュール（計 30）の公開関数 | 556 | 575 |
| 上記に `std::mark::pcatools` を加えた公開関数 | 571 | 596 |
| 作図を含む構造体と role | 67 | 68 |
| 作図を含むメソッドの宣言数 | 608 | 641 |
| 同じ名前をまとめたメソッド数 | 433 | 457 |
| `examples/bioc` とサブディレクトリの `.yu` | 28 | 29 |

[ガイドの検査](../../tools/bioc/check_guide.py)は 31 モジュールのトップレベルにある `pub` を数える。
[メソッドの検査](../../tools/bioc/check_methods.py)は宣言元と名前の組で数え、
関数呼び出しまたは小さい入力の期待値と突き合わせる。同名のメソッドを別の型に追加すると、
宣言数だけが増える。R のパッケージ数を分母とする移植率には換算しない。

[公開名の検査](../../tools/bioc/check_exports.py)では配布ソースの `DESCRIPTION` と
`NAMESPACE` を展開せずに読み、手引きの表とライブラリの宣言を比較した。

| 配布ソース | R での範囲 | Yulang の対応先 |
| --- | --- | --- |
| [MatrixGenerics](../../examples/bioc/matrix-generics.md) 1.22.0、1.26.0 | `row`、`col` から始まる 76 名 | 72 メソッド。別名を含む |
| [PCAtools](../../examples/bioc/pcatools.md) 2.22.4 | 13 名 | 13 関数 |
| PCAtools 2.26.0 | 15 名 | 14 関数と `encircle_layer` 型 |

R 4.5.2 に読み込んだ MatrixGenerics 1.18.1 と PCAtools 2.22.4、2.26.0 でも、
それぞれ 76 名、13 名、15 名を照合した。
R の S4 オブジェクト、ggplot2 のレイヤー合成、個々の引数の互換性はこの数に含まない。

## 行列と注釈

- [走査の計測](2026-12-26-bioc-scans.md)では、192 行 128 列、非ゼロ 1,536 個の入力で、
  圧縮列の集計・行列ベクトル積・加算を組み合わせた計算が 2.58 倍、行・列ブロックの読み出しが
  2.51 倍になった。通常の遅延行列では、修正後の中央値は小さくなったが速度差は未確定。
- [圧縮列](../../tools/bioc/compare_sparse.py)を Matrix 1.7.4、sparseMatrixStats 1.18.0、
  SparseArray 1.6.2 と照合した。逆順にした列を引いて打ち消しを含む結果の列ポインター・
  行番号・値を比較した。`matrix_region` は圧縮列とその遅延ビューから同じ部分を読み出して
  R の範囲指定と比較した。選択、積、結合、46 種類の集計と Matrix Market の入出力も一致した。
- 2 行 3 列で非ゼロの位置を変えた二つの行列の全 4,096 組を加算し、Python で組み立てた
  列ポインター、行番号、値と比較した。4 行 3 列の表の空の範囲を含む全 150 通りの長方形は、
  圧縮列、その遅延ビュー、密な行を持つ遅延行列の 3 通りで Python のスライスと一致した。
- [行と列の集計](../../tools/bioc/compare_summaries.py)は、密・遅延・疎行列の 5,676 セル、
  欠損のある 9,108 セル、長い軸の分位点 168 件を照合した。
  [系列](../../tools/bioc/compare_series.py)では累積値・差分・度数・グループ集計 390 件と
  圧縮列の差分 66 件が一致した。
- [分割計算](../../tools/bioc/compare_sources.py)は BiocSingular 1.22.0、DelayedArray 0.32.0、
  ScaledMatrix 1.14.0 と、特異ベクトルの有無を変えた SVD 23 例と新しい観測への予測を含む
  PCA 21 例を照合した。
- [欠損](../../tools/bioc/compare_missing.py)は MatrixGenerics と 480 件、Python と 84 件、
  R の集計・順位・推定と 642 件、学習時の補完値による新しい観測の射影と 12 件を照合した。
  [近似計算](../../tools/bioc/compare_randomized.py)は NumPy 2.3.5 で 15 例の部分空間反復を追い、
  再構成、分散、予測を検査した。近似解が常に完全な SVD と一致するとは仮定しない。
- [注釈の追加と選択](../../examples/bioc/annotations.md)では、SummarizedExperiment 1.36.0、
  SingleCellExperiment 1.28.1、MultiAssayExperiment 1.32.0 と、行列・注釈・座標・
  別の測定表の順序と同じ対象からの反復観測を照合した。見つからない ID、重複した ID、
  同名の列、空の選択、遅延行列の値を読まずに行える操作は Rust の回帰テストで検査した。
- [HDF5 の読み書き](../../tools/bioc/compare_hdf5.py)は HDF5Array 1.34.0、rhdf5 2.50.2、
  h5py 3.16.0、NumPy 2.3.5 を使用した。密行列の長方形 36 件、疎行列の長方形 120 件、
  ネイティブ版からの疎行列の直接読み出し 20 件、重複座標の拒否、欠損の区別、
  ID と向きを保った保存、`prcomp` と NumPy SVD による予測の比較が通った。
  共有環境で R の起動を含む 1 件が 120 秒の制限に達し、同じコマンドを再実行して全件通過した。

## 主成分と図

[比較用の入力と計算](../../tools/bioc/compare.py)では、PCAtools 2.22.4、2.26.0 から得た
19 例を密行列、圧縮列の分割読み出し、特徴量ファイルで照合した。
2.26.0 では HDF5 からの直接読み出しでも 19 例と行を並べ替えた予測を照合した。
軸の符号をそろえ、特異値が重なるときは部分空間を比較した。基本の許容誤差は相対 `2e-10`、
絶対 `2e-12`。関数 `loading_profile` には軸の並べ替えと 1 軸だけの選択を与えた。
`getLoadings` の出力から R で求めた順位、上位 3 項目の各軸での負荷量、二乗の割合と合計を比較した。
各軸の分母には学習に残した項目をすべて含めた。

[囲み線の比較](../../tools/bioc/check_encircle.py)は幅 400、高さ 240 の領域を使う。
PCAtools 2.26.0 の設定を省略した場合、開いた曲線と閉じた曲線、形状の両端を含む指定、
重複点、1 点、2 点、水平・垂直・斜めの直線上の点を含めた。
閉じた線だけは、同じ向きを保ったまま始点の移動を許す。開いた線は両端の順序も検査する。

- 制御点の各座標を相対 `1e-12`、絶対 `1e-10` の許容誤差で比較した。
- 曲線の標本点から相手の折れ線までの最短距離を両方向で調べ、その最大値をパネル幅で割った。
  24 例で PCAtools から得た曲線との差は幅の約 0.030% 以内だった。これは測定した例での値であり、
  任意の曲線の誤差上限ではない。各区間を 32 分割する。
- 不規則な形では、最も低い頂点を始点にすると R 4.5.2 と開いた線の切れ目が異なる。
  凸包の頂点だけの平均の高さで右側の辺を見つけ、その次の頂点から始めるように修正した。
  同じ頂点が繰り返されている場合も検査した。[R の手引き](https://stat.ethz.ch/R-manual/R-devel/library/grDevices/html/chull.html)
  では頂点の向きを規定するが、始点までは固定していない。
- 上記 24 例とは別に、種 `26012026` で生成した点群 128 組に先頭の点を 0〜5 回追加した。
  直線、開いた線、余白 0 に固定した。R 側で先に同一座標をまとめると、全 128 組で
  始点を含めて頂点列が一致した。同一座標をそのまま渡すと、`chull` で 7 組、PCAtools の
  描画用オブジェクトで 4 組に重複した頂点が残った。Yulang は凸包に重複を残さない。
  余白を計算する中心には重複点を含める。重複点がある場合の曲線の完全一致は保証しない。
- [部屋の響きの例](../../examples/yumark_statistics/pcatools_profile.yu)で第 3 主成分の寄与率は
  19.2%。上位 5 項目がこの軸の負荷量の二乗和に占める割合は 83.5%。
  [得点図](../../examples/yumark_statistics/pcatools_profile-1.png)と
  [負荷量・内訳](../../examples/yumark_statistics/pcatools_profile-2.png)で分母の違いを読める。

## ガイドと実行環境

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が通った。
  `script_stats` のリリースビルドは 506 件が通過し、失敗・無視・絞り込みはすべて 0 件。
  `bioc` で始まるモジュールに属するテストは 167 件あり、うち 7 件が
  [新しい作図と負荷量の検査](../../crates/yu-core/tests/script_stats/bioc_pca_graphics.rs)。
- ガイド 90 本を実行した。環境に依存しない 79 本のうち 57 本は期待出力と一致し、残りの
  22 本とローカルファイルを読む 11 本は実行成功と出力の有無を検査した。
  641 件のメソッドは 51 本のプログラムで検査した。
- [Wasm との比較](../../tools/stats/compare-wasm.mjs)ではガイド 79 本、メソッド 50 本、
  数値・作図の照合用 157 本の計 286 本を実行した。Playground の初回 `run` と再実行
  `rerun` のどちらでも、ネイティブ版の標準出力と一致した。ファイルを直接扱う
  ガイド 11 本とメソッドの検査 1 本はネイティブ版だけで実行した。
- [作図の検査](../../tools/stats/check_figures.py)では統計図 25 件と主成分の図 15 件で
  メソッドと関数の寸法・描画命令が一致した。原稿 7 本の PDF 10 ページと HTML 内の
  SVG 25 図を検査した。新しい原稿は 2 ページの見本画像を目視でも確認した。
  `math_pdf` のビルドで既存の `spec` フィールド、`Dimensions` 型、`dimensions` 関数に
  未使用の警告が出た。

## モデルで扱う条件

| 対象 | 条件と結論 |
| --- | --- |
| [`BiocSparse.rowOrder`](../../lean/Yulang/BiocSparse.lean) | 任意の蓄積関数と初期値について、走査後の 1 行を取ることと、その行に絞って入力順に畳み込むことが一致する |
| `BiocSparse.cursorStep` | 行番号が狭義昇順で現在位置より前の要素が残っていなければ、次の行まで進める操作は先頭を高々 1 個落とすだけでよい |
| [`Bioc.attachFields`](../../lean/Yulang/BiocAlignment.lean) | 指定した各キーを引いた先のキーが元と一致するなら、左のラベル列と右の値の対応が保たれる |
| `Bioc.projectPrimary` | 観測から対象への対応が単射でなくても、観測 ID と対象の値が同じ観測順に並ぶ |
| `Bioc.outlineAffine` | 係数を固定した曲線の標本点について、1 座標の拡縮と平行移動を標本化の前後で交換できる |
| `Bioc.loadingCoverage` | 全項目の二乗和に対する逆数と表示順が与えられたとき、表示分と残りの百分率の合計は 100 になる |

最後の二つは可換環の恒等式。浮動小数点の誤差、凸包・スプライン係数の計算、
R の実装との同値、Rust での実行全体はこれらの主張に含まれない。

Lean 4.35.0 で `lake build --wfail` が 2,719 ジョブを完了した。
[CI](../../.github/workflows/lean.yml) と同じ 24 本の実行例が `--trust=0` で通った。
[Audit.lean](../../lean/Audit.lean) は `Yulang` の 149,162 宣言と `SpecExamples` の
41 宣言について、公理への依存が許可された範囲内にあることを確認した。
上記 6 件の `#print axioms` は両モジュールだけを読み込んで実行した結果と一致した。
`projectPrimary` と `rowOrder` は `propext` のみ、
`attachFields` と `cursorStep` は `propext` と `Quot.sound`、
`outlineAffine` と `loadingCoverage` はさらに `Classical.choice` に依存した。

## 再実行

リポジトリのルートで、専用の `CARGO_TARGET_DIR` を指定して実行する。
R のインストール済みパッケージを照合する場合、各版の `PCAtools` を別のライブラリパスに置く。
`--pcatools` を付けた作図の検査は 2.26.0 を選ぶ。

```sh
export YULANG_CACHE=off
out="$CARGO_TARGET_DIR"
cli="$out/release/yulang"
inputs=$(mktemp -d)
cargo build --locked --release -p yu-core --features syntax,pdf --lib --bin yulang --example math_pdf
cargo test --locked --release -p yu-core --features syntax,pdf --test script_stats -- --test-threads=2
python3 -B tools/bioc/check_exports.py
python3 -B tools/bioc/check_guide.py "$cli" --write-yu "$inputs/guide"
python3 -B tools/bioc/check_methods.py "$cli" --write-yu "$inputs/methods"
python3 -B tools/bioc/compare.py "$cli" --write-yu "$inputs/pca"
for part in sources sparse summaries series missing randomized; do
  python3 -B "tools/bioc/compare_$part.py" "$cli" --write-yu "$inputs/$part"
done
python3 -B tools/bioc/check_encircle.py "$cli" --hulls
python3 -B tools/bioc/check_encircle.py "$cli" --pcatools --hulls --write-yu "$inputs/curves"
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
```

HDF5 には別のビルド先を使う。ここでは同梱ライブラリのビルドに CMake 4.2.3 を使用した。
R の HDF5Array と rhdf5、Python の h5py と NumPy が必要になる。

```sh
h5="$out/hdf5"
cargo build --locked --release --target-dir "$h5" -p yu-core --features syntax,hdf5 --bin yulang
python3 -B tools/bioc/compare.py "$h5/release/yulang" --hdf5
python3 -B tools/bioc/compare_hdf5.py "$h5/release/yulang" --host --r
```

Wasm は `wasm-bindgen` 0.2.130 と Node.js 26.14.0 を使用した。`--write-yu` で残した
入力のうち、ローカルファイルやホスト固有の機能が必要なプログラムは再生の対象外。

```sh
pkg="$out/browser"
mkdir -p "$pkg"
cargo rustc --locked --target-dir "$out/web" -p yu-playground --target wasm32-unknown-unknown \
  --lib --release -- -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$pkg" "$out/web/wasm32-unknown-unknown/release/yu_playground.wasm"
echo '{"type":"module"}' > "$pkg/package.json"
node --max-old-space-size=2048 tools/stats/compare-wasm.mjs "$cli" "$pkg" \
  "$inputs/guide/"*.yu "$inputs/methods/"*.yu
node --max-old-space-size=2048 tools/stats/compare-wasm.mjs "$cli" "$pkg" \
  "$inputs/pca/"*.yu "$inputs/sparse/"*.yu "$inputs/sources/"*.yu "$inputs/curves/"*.yu \
  "$inputs/summaries/"*.yu "$inputs/missing/"*.yu "$inputs/series/"*.yu "$inputs/randomized/"*.yu
```

Lean の対象は [CI の検査](../../.github/workflows/lean.yml)に合わせた。

```sh
(
  set -eu
  cd lean
  lake build --wfail
  lake env lean --trust=0 Audit.lean
  for src in $(awk '$1=="lake" && $5=="--run" {print $6}' ../.github/workflows/lean.yml); do
    lake env lean --trust=0 --run "$src"
  done
)
```
