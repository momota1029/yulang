# 注釈のある行列を Yuami で扱う

`std::bioc` は [Bioconductor](https://bioconductor.org/) のデータ構造と計算のうち、
行列・注釈・観測の対応、主成分分析、整数区間などを扱う。以下の例では架空の地点と測定器を使う。
Yuami の実行例は標準ライブラリを使う。[HDF5](hdf5.md) の実ファイルを
直接開く例ではネイティブ版の `hdf5` 機能を有効にする。独立した変換ツールは
Rust 版と h5py・NumPy を使う Python 版から選べる。
R のオブジェクトや S4 の継承関係は移植しない。

R の関数名や分割の設定名から探すには [MatrixGenerics](matrix-generics.md)、
[PCAtools](pcatools.md)、[bluster](bluster.md) の索引を参照。

実験と PCAtools では **行が特徴量、列がサンプル**。行・列・測定行列の位置は 0 から数える。
以下は地点 `c` と `a` をこの順に取り、各測定値と地点の注釈を一緒に表示する例。

```yuami
use std::bioc::*
use std::bioc::matrix::*

my rows = [["channel"],["rate"],["gain"]]
my cols = [["site","group"],["a","A"],["b","A"],["c","B"]]
my values: array (array float) = [[1,3,5],[2,4,8]]
my e = experiment rows cols values
my sub = e.take_samples [2,0]
say sub.col_data
say: sub.assay_array_at 0
say: sub.assay_array_at(0).row_means
```

```text
[[site, group], [c, B], [a, A]]
[[5.0, 1.0], [8.0, 2.0]]
[3.0, 5.0]
```

## 目的別の入口

R の関数名が分かる場合は [MatrixGenerics の行・列関数の対応表](matrix-generics.md)から探せる。

| 目的 | モジュール | 実行例 |
| --- | --- | --- |
| 同じ行・列を持つ複数の行列、注釈の整列 | `std::bioc` | [experiments.yu](experiments.yu) |
| ID での部分選択、別表の注釈を追加、同じ地点の反復観測 | `std::bioc` ほか | [手引き](annotations.md)、[annotations.yu](annotations.yu) |
| 疎行列・遅延行列を注釈とまとめて選択、結合 | `std::bioc::views` | [手引き](views.md)、[views.yu](views.yu) |
| 次元削減の座標、別の特徴量を持つ行列 | `std::bioc::single_cell` | [experiments.yu](experiments.yu) |
| 測定ごとに列が異なる場合の対応、反復測定 | `std::bioc::multi_assay` | [multi_assay.yu](multi_assay.yu) |
| 行・列ごとの集計、必要な部分だけ読み出す計算 | `std::bioc::matrix`、`std::bioc::delayed` | [matrix.yu](matrix.yu) |
| 欠損位置の指定、観測値の集計、補完 | `std::bioc::missing` | [手引き](missing.md)、[補完と別の地点への射影](observed_pca.yu) |
| 累積値、差分、度数表、グループ平均 | `std::bioc::series` | [手引き](series.md) |
| 行列の分割読み出し、標準化、元の単位への復元、変換後の積 | `std::bioc::delayed`、`std::bioc::scaled`、`std::bioc::products` | [手引き](sources.md)、[sources.yu](sources.yu) |
| 疎行列の圧縮・空の軸の選択・Matrix Market 形式の入出力 | `std::bioc::sparse`、`std::bioc::compact`、`std::bioc::matrix_market` | [手引き](sparse.md)、[sparse.yu](sparse.yu) |
| FASTQ、gzip、ローカル SRA の読み出しと FASTQ 出力 | `std::bioc::fastq` | [手引き](fastq.md)、[to_fastq.yu](fastq/to_fastq.yu) |
| R1 と R2 の照合と交互に並べた FASTQ の出力 | `std::bioc::fastq` | [別々のファイルを読む](fastq.md#r1-と-r2-が別のファイルにある場合)、[interleave.yu](fastq/interleave.yu) |
| Hi-C 接触表の `.pairs` と `.pairs.gz` の入出力 | `std::bioc::pairs` | [手引き](pairs.md)、[count.yu](pairs/count.yu) |
| CSV と TSV の行を順に処理する PCA、別ファイルへの射影 | `std::bioc::files`、`std::bioc::file_pca` | [手引き](files.md)、[files/pca.yu](files/pca.yu) |
| ID 付き CSV・TSV と座標の分割出力、HDF5 との交換 | `std::bioc::exchange`、`std::bioc::matrix_market` | [手引き](exchange.md)、[exchange.yu](exchange.yu)、[HDF5](hdf5.md) |
| HDF5 の範囲読み出し・分割保存、NA と NaN の区別 | `std::bioc::hdf5` | [手引き](hdf5.md#yulang-で直接読み書きする)、[copy_blocks.yu](hdf5/copy_blocks.yu) |
| 欠損を保った行・ブロック単位の読み出しと書き出し | `std::bioc::masked_files` | [入力](files.md)、[出力](exchange.md)、[TSV への変換](files/masked_tsv.yu) |
| 分割して計算する SVD と PCA | `std::bioc::singular` | [手引き](decomposition.md)、[decomposition.yu](decomposition.yu) |
| 少数の成分を求める近似 SVD と PCA | `std::bioc::randomized`、`std::bioc::pcatools` | [手引き](randomized.md)、[randomized.yu](randomized.yu) |
| PCAtools 形式の特徴量ファイル、行 ID による予測 | `std::bioc::pcatools_file` | [手引き](files.md#特徴量が行のファイル)、[files/feature_pca.yu](files/feature_pca.yu) |
| PCAtools 形式の PCA、成分数の選択、後続サンプルの射影 | `std::bioc::pcatools` | [手引き](pcatools.md)、[pcatools.yu](pcatools.yu) |
| 点・主成分得点の最近傍、半径内の点、相互近傍 | `std::bioc::neighbors` | [手引き](neighbors.md)、[新しい地点の照合](neighbors.yu) |
| 地図に残った近傍、離れた点・近づいた点の順位、同順位による一致率の幅 | `std::bioc::manifold` | [近傍の保存を調べる](manifold.md) |
| 同じ行を使う地図、近傍の入れ替わり、順位と一致率の図 | `std::mark::manifold` | [地図を左右に並べて読む](maps.md) |
| 回転・反転と縮尺、目印の重み、対応を入れ替える検定 | `std::bioc::procrustes` | [二つの配置を重ねる](procrustes.md) |
| 道沿いの距離と経路、Isomap、代表点の自動選択と追加点の投影 | `std::bioc::isomap` | [曲がった道を展開する](isomap.md) |
| t-SNE、近傍の確率と勾配、座標の初期値と途中からの再開 | `std::bioc::tsne` | [t-SNE で近所を描く](tsne.md) |
| 2 次元 t-SNE の疎な近傍と四分木による近似 | `std::bioc::barnes_hut` | [Barnes–Hut 法](tsne.md#遠い点をまとめる) |
| UMAP の重み付きグラフ、スペクトル初期配置と追加点の投影 | `std::bioc::umap` | [UMAP の近さを調べて配置する](umap.md) |
| 近傍グラフ・共有近傍グラフの疎な隣接行列 | `std::bioc::graphs` | [手引き](neighbors.md#近傍をグラフにする) |
| 近傍を数歩たどったときの到達確率、隣り合う群の結合 | `std::bioc::walktrap` | [Walktrap](walktrap.md) |
| グラフの分割、群の境目と対応の比較、群別集計 | `std::bioc::communities`、`std::bioc::bluster` | [手引き](clusters.md)、[6 地点の集計](clusters.yu) |
| 混合表の距離と主座標、距離の再現誤差 | `std::stats::gower`、`std::stats::ordination` | [Gower 距離](../stats/gower.md)、[主座標分析](../stats/ordination.md)、[図書館の図](../yumark_statistics/ordination.yu) |
| 大きな表で代表点だけを使い、他の点への投影を確かめる | `std::stats::distance`、`std::stats::ordination` | [行番号による距離](../stats/clustering.md#自作の距離を渡す)、[代表点](../stats/ordination.md#代表点で軸を決め必要な行だけを投影する)、[展示室の図](../yumark_statistics/landmarks.yu) |
| 群数の候補と参照分布の比較 | `std::stats::gap`、`std::mark::clusters` | [Gap 統計量](../stats/gap.md)、[週末の利用者数](../yumark_statistics/gap.yu) |
| 条件を変えた分割と、行を引き直したときの安定性 | `std::bioc::stability` | [手引き](stability.md)、[Ward 法での比較](stability.yu) |
| 複数の分割に共通する群、投票と重心の再分割 | `std::bioc::ensemble` | [手引き](ensemble.md)、[8 地点の比較](ensemble.yu) |
| 両軸の並べ替え、樹形図、値付きヒートマップ | `std::bioc::ensemble`、`std::mark::clusters` | [手引き](heatmaps.md)、[9 地点の増減](../yumark_statistics/clustered_matrix.yu) |
| k-means++、データを分けて中心を更新するミニバッチ k-means | `std::bioc::minibatch` | [手引き](minibatch.md)、[CSV を読みながら学習する](files/minibatch.yu) |
| 群の数を指定せず、各群を代表する観測を探す | `std::bioc::affinity` | [アフィニティ伝播](affinity.md) |
| 似た観測の配置、区画ごとの件数・成分・隣接距離 | `std::bioc::som`、`std::mark::clusters` | [自己組織化マップ](som.md)、[自転車の増減](../yumark_statistics/som.yu) |
| 件数の内訳で分け、群ごとの確率を新しい行に返す | `std::bioc::dmm` | [ディリクレ多項分布の混合モデル](dmm.md) |
| 主成分上のグラフ、シルエット幅と近傍純度、異なる分割の対応を示す帯 | `std::mark::clusters` | [通行量から地点を分ける](../yumark_statistics/README.md#通行量から地点を分ける) |
| 寄与率、得点と負荷量、相関の作図 | `std::mark::pcatools` | [YuMark 原稿](../yumark_statistics/pcatools.yu) |
| 群の囲み線、複数の主成分で比べる負荷量とその二乗の内訳 | `std::mark::pcatools` | [手引き](pcatools.md#同じ項目を複数の軸で比べる)、[部屋の響き](../yumark_statistics/pcatools_profile.yu) |
| 区間の重なり、被覆、連長圧縮 | `std::bioc::ranges`、`std::bioc::vectors` | [ranges.yu](ranges.yu) |
| 連続する測定値・ラベルの圧縮、マスクでの選択と集計 | `std::bioc::vectors` | [手引き](vectors.md) |
| ID の対応、ゼロを含む列の統計量、近傍の処理を自分で組み立てる | `std::bioc` ほか | [自作の処理に使う部品](helpers.md) |

リポジトリのルートから実行する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yuami
out=${CARGO_TARGET_DIR:-target}
for src in examples/bioc/*.yu; do
  "$out/release/yuami" run "$src"
done
```

## 主成分分析の入口を選ぶ

`k` は必要な成分数。通常法で先頭だけ欲しいときは `rank=just k` を指定する。
[近似法](randomized.md)は、少数の成分でよく、近似による差を許容できる場合に選ぶ。

| 入力 | 行の意味 | 通常法 | 近似法 |
| --- | --- | --- | --- |
| [疎行列・遅延行列](decomposition.md) `m` | サンプル | `run_pca(m)` | `run_random_pca(k,m)` |
| 同じ入力を [PCAtools](pcatools.md) の向きで使う | 特徴量 | `pca_source(m)` | `random_pca_source(k,m)` |
| 実験 `e` の最初の測定 | 特徴量 | `assay_pca(0,e)` | `random_assay_pca(k,0,e)` |
| [CSV・TSV](files.md) `file` | サンプル | `fit_file_pca(file)` | — |
| [ID 列付き CSV・TSV](files.md#特徴量が行のファイル) `file` | 特徴量 | `pca_feature_file(file)` | `random_feature_pca(k,file)` |
| [開いた HDF5 の表](hdf5.md#hdf5-から主成分を求める) `file` | 特徴量 | `pca_h5(file)` | `random_h5_pca(k,file)` |

サンプルを行に置くと、学習時と同じ順の変数を `predict_rows` に渡せる。
`fit_file_pca` では得点を必要なときに `fold_score_blocks` で集計する。
特徴量を行に置くと、`pca_result` の `top_loadings`、`scree_data` や
[作図](pcatools.md#図を-yumark-に置く)を使える。`project_source` と
`project_feature_file` は、予測用の行を特徴量 ID で学習時の順番に合わせる。

圧縮行列と PCA の結果は `say` で大きさを確認できる。`nnz` は保存した非ゼロの個数、
`kept` は解析に残した特徴量の個数を表す。同じ要約を文字列として使うときは
`m.show`、`fit.show` を使う。得点は `fit.rotated`、負荷量は `fit.loadings` から取り出せる。

```yuami
use std::bioc::sparse::*
use std::bioc::pcatools::*
my m = sparsify [[1.0,2.0],[0.0,5.0]]
my fit = pca_source(rank=just 1,m)
say m
say fit
```

```text
compressed_matrix(2 x 2, nnz=3)
pca_result(samples=2, kept=2, components=1)
```

## 測定行列と注釈を結び付ける

[SummarizedExperiment](https://bioconductor.org/packages/release/bioc/vignettes/SummarizedExperiment/inst/doc/SummarizedExperiment.html)
のように、`summarized_experiment` に `row_data`、`col_data`、`assays` を保持する。
注釈はヘッダーを含む `list (list str)`。第 0 列を各軸の ID にする。
ID は空文字と重複を認めず、`"01"` と `"1"` は異なる。文字列はラベルや表の値として使い、
式や関数名として評価しない。数値の行列には有限値を渡す。

| 入力 | 呼び出し |
| --- | --- |
| 値だけでよい。両軸を `"0"`、`"1"`、… と自動で命名する | `matrix_experiment m`、二重配列なら `array_experiment m` |
| 両軸に ID を付ける | `summarized row_ids col_ids m` |
| 行・列に任意の注釈を付ける | `experiment row_data col_data m` |
| ヘッダーがサンプル ID、第 0 列が特徴量 ID の数値表 | `experiment_table table` |
| 行・列の注釈を共有する複数の測定行列 | `experiment_assays row_data col_data layers` |

測定値の格納型は `array (array (array float))`。`layers[測定][特徴量][サンプル]` の順で参照する。
`assay_array` はリストの各行と外側を配列にする。`e.assay_array_at 0` で二重配列をそのまま取り出せる。
`e.assay_at 0` は行を `list float` として読める `array (list float)` を返し、
[既存の統計関数](../stats/README.md)に渡せる。要素型が不変である点は
[配列の仕様](../../spec/04b-arrays.md)を参照。`+` で連結した結果を再び配列にするには `[..xs]` を使う。

```yuami
use std::bioc::*
use std::stats::multivariate::*

my xs: array (array (array float)) = [[[1,2],[3,4]],[[5,6],[7,8]]]
my e = experiment_assays [["f"],["x"],["y"]] [["s"],["a"],["b"]] xs
my m: array (array float) = e.assay_array_at 1
say m[0][1]
say: transpose: e.assay_at 1
say: e.with_assay_at(0,[[10,20],[30,40]]).assay_array_at 0
say xs[0]
```

- `e.experiment_size` の `features`、`samples`、`assays` が各軸の長さ。
  `row_ids`、`col_ids`、`assay_at`、`assay_array_at`、`experiment_size` は
  主たる実験を `as_experiment` で公開する型に `Assays` が提供する。
- `with_row_data` と `with_col_data` は ID の集合が等しいことを確かめ、現在の順序へ整列する。
- 既存の注釈に列を足すには [`annotate_features` と `annotate_samples`](annotations.md) を使う。
- `add_assay`、`with_assay_at`、`select_assays` は行・列の順序を保つ。測定行列は最低 1 枚必要。
- `e.subset_experiment rows cols` は全行列と両方の注釈を同時に切り出す。
  片方なら `take_features` と `take_samples` を使う。空の選択でも他方の軸の注釈は残る。
  実験内で ID が重複する選択は拒む。全 ID の並べ替えには `align_features` と `align_samples` を使う。
- `left.combine_samples right` は特徴量 ID、`left.combine_features right` はサンプル ID を左の順にそろえる。
  共有する軸の注釈、連結する軸の見出し、測定行列の枚数が一致することを確かめる。
  測定行列どうしは位置で組にする。

## 座標や別の測定を保存する

[SingleCellExperiment](https://bioconductor.org/packages/release/bioc/vignettes/SingleCellExperiment/inst/doc/intro.html)
に対応する `single_cell_experiment` は `single_cell e` で作る。
`s.add_reduced_dim ids values` には **サンプルが行** の座標と対応する ID を渡す。
`s.add_pca fit` は [PCA の結果](pcatools.md)から同じ操作を行う。取得は `s.reduced_dim_at 0`。

`s.add_alt_exp other` は別の特徴量を持つ実験をサンプル ID でそろえる。
`alt_exp_at` で取り出し、`swap_alt_exp` で主たる実験と注釈ごと入れ替える。
`select_cells` は各測定行列の列と座標の行を同じ順に選ぶ。
`select_main_features` は主たる実験の特徴量だけを選び、`subset_cells` は両方を指定する。

## 測定に欠落や繰り返しがあるとき

[MultiAssayExperiment](https://bioconductor.org/packages/release/bioc/vignettes/MultiAssayExperiment/inst/doc/MultiAssayExperiment.html)
の `sampleMap` に当たる対応を、実験ごとに「この観測列は対象表の何行目か」で持つ。
[例](multi_assay.yu)では地点が対象、各測定器の記録が観測列。地点 Q は一方で 2 回、もう一方で 1 回現れる。

```yuami
use std::bioc::*
use std::bioc::multi_assay::*

my sites = [["id"],["P"],["Q"],["R"]]
my a = summarized ["x"] ["a1","a2","a3","a4"] [[1,3,5,7]]
my b = summarized ["y"] ["b1","b2"] [[6,4]]
my m = multi_assay sites [a,b] [[1,0,1,2],[2,1]]
say m.primary_counts
say m.complete_primaries
my common = m.intersect_columns.merge_replicates
say common.primary_ids
say: common.experiment_at(0).assay_at 0
```

`multi_assay_by` は見出し付きの「観測 ID、対象 ID」の 2 列表を実験ごとに受け取る。
どちらの構築法も `multi_assay_experiment` を返す。

| 操作 | 意味 |
| --- | --- |
| `primary_ids`、`experiment_at`、`primary_data_at` | 対象 ID、指定実験、観測列順で繰り返した対象表 |
| `primary_groups_at`、`primary_counts` | 対象ごとの観測位置。件数表は対象 × 実験 |
| `complete_primaries`、`replicated_primaries` | 全実験にある対象のマスク、対象 × 実験の反復マスク |
| `select_primaries`、`select_experiments` | 対象または実験の選択。対象内の観測順を保つ |
| `intersect_columns` | 全実験にある対象だけを残す |
| `merge_replicates`、`merge_replicates_by maximum` | 対象ごとに平均、または渡した関数で集約する |

集約後の列の注釈は対象表から作る。観測がない対象について値 0 の列は作らない。

## 行・列ごとの統計量とブロック処理

[MatrixGenerics](https://bioconductor.org/packages/release/bioc/html/MatrixGenerics.html)
に対応する `MatrixSummaries` では、`m.row_means` と `row_means m` を同じ結果にしている。
有限値の長方形行列が必要。空の軸は集計前に判定する。
自作の集計は `m.summarize_rows f`、`m.summarize_cols f` で 1 行、1 列ずつ関数に渡せる。

| 行ごと | 列ごと | 内容 |
| --- | --- | --- |
| `row_sums`、`row_means` | `col_sums`、`col_means` | 合計、平均 |
| `row_vars`、`row_sds` | `col_vars`、`col_sds` | 分母が標本数 − 1 の分散、標準偏差 |
| `row_medians`、`row_iqrs`、`row_mads` | `col_medians`、`col_iqrs`、`col_mads` | 中央値、四分位範囲、絶対偏差の中央値の 1.4826 倍 |
| `row_mins`、`row_maxs`、`row_ranges` | `col_mins`、`col_maxs`、`col_ranges` | 最小値、最大値、両者の組 |
| `row_quantiles ps` | `col_quantiles ps` | R の type 7。結果の列は `ps` の順 |
| `row_ranks` | `col_ranks` | 同順位には平均順位を使い、入力と同じ形に戻す |
| `row_weighted_means ws` | `col_weighted_means ws` | それぞれ列数、行数に合う重みを使う |
| `row_counts x`、`row_log_sum_exps` | `col_counts x`、`col_log_sum_exps` | 値 `x` の個数、指数和の対数 |

[重み付き集計と行・列の選択](summaries.md)では、相対重みと反復回数の使い分け、
中央値の補間、各行から一つずつ値を取り出す方法を扱う。
[累積値と差分](series.md)では、離れた 2 点の差と、隣接差分を繰り返した後のばらつきを区別する。

[DelayedArray](https://bioconductor.org/packages/release/bioc/html/DelayedArray.html)
のように必要な要素を読み出す場合、`delayed n p read` で `delayed_matrix` を作る。
`delayed_assay 0 e` は既存の配列を基にする。
`delayed_map`、`delayed_subset`、`delayed_transpose` は読み出し関数を合成する。
`matrix_block rows cols source` は指定部分、`realize_matrix source` は全体を計算する。
位置を指定するブロックでは同じ列を何度でも選べる。

```yuami
use std::bioc::matrix::*
use std::bioc::delayed::*

my m = delayed 5 2: \i j -> 1.0*(2*i+j)
say: m.block [3,1] [1,0,1]
say: m.map_row_blocks 2: \start block -> block.row_sums
my step acc start block = acc+[(start,block.col_means)]
say: m.fold_row_blocks 2 [] step
```

`map_row_blocks` は各ブロックの結果を並べ、`fold_row_blocks` は状態を更新する。
関数には行の開始位置と、その位置からの行列を渡す。行数が割り切れなければ最後だけ短くなる。
行数 0 のときはコールバックを呼ばない。`MatrixSource` の `matrix_rows`、`matrix_cols`、
`matrix_value` を自作型に実装した[対角行列の例](matrix.yu)では 50,000 × 50,000 のうち 4 要素だけを読む。
`delayed_matrix` 自体は読み出した結果を保存しない。疎な場合は[列の圧縮とファイル入出力](sparse.md)も利用できる。

### 長さの違うブロックをまとめる

集計前の位置の一覧など、行ごとに長さが違う値は三重の `list` にも入る。
この例では `flatten` がブロックの境界を 1 段だけ外すので、空の行は残る。
`&next[0]` で先頭のブロックを差し替えても、元の `batches` はそのまま使える。

```yuami
my flatten blocks = blocks.fold []: \rows block -> rows+block
my batches: list (list (list int)) = [[[3,4]],[],[[5],[],[6,7]]]
say: batches[2][2][0]
say: flatten batches
my $next = batches
&next[0] = [[9],[10]]
say $next
say batches
```

```text
6
[[3, 4], [5], [], [6, 7]]
[[[9], [10]], [], [[5], [], [6, 7]]]
[[[3, 4]], [], [[5], [], [6, 7]]]
```

## 整数区間と連長圧縮

[IRanges](https://bioconductor.org/packages/release/bioc/html/IRanges.html) のような
`integer_ranges` は `iranges starts widths`、または両端を含む `ranges_from_ends starts ends` で作る。
`range_ends` は開始位置 + 幅 − 1。`take_ranges` と `shift_ranges` で選択と平行移動ができる。
座標そのものは任意の整数。区間番号と圧縮列内の位置は 0 から数える。

```yuami
use std::bioc::ranges::*
use std::bioc::vectors::*

my busy = ranges_from_ends [3,5,9] [6,7,10]
my visits = iranges [1,4,8] [1,3,1]
my h = visits.find_overlaps busy
say (h.queries,h.subjects,h.query_counts)
my profile = busy.coverage_window 1 10
say (profile.values,profile.lengths)
say: profile.window_runs(2,5).decode_runs
```

- `find_overlaps` の `hits` は照会側、相手側の元の位置の順に並ぶ。
  `query_counts`、`subject_counts` は一致がないものも数え、`reverse_hits` は左右を交換する。
  個数か有無だけでよいときは `count_overlaps`、`overlaps_any` を使う。
- `reduce_ranges` は重なった区間と隣接した区間をつなぐ。`disjoin_ranges` は各境界で分ける。
  `range_union`、`intersect_ranges`、`setdiff_ranges`、`gaps lo hi` はそれぞれ和集合、共通部分、
  差集合、両端を含む指定範囲内の空き区間を返す。
- 幅 0 は境界を表す。相手の開始位置と終了位置 + 1 の**間**にあるときだけ重なりに数える。
  孤立した境界は `reduce_ranges` で残り、被覆や集合演算には点を加えない。
- `coverage` は座標 1 から最大終了位置までの被覆数。
  `coverage_window lo width` は任意の開始位置と長さ、`weighted_coverage lo width weights` は
  さらに各区間の整数の重みを指定する。座標の総数に比例する領域を確保せず、
  [S4Vectors](https://bioconductor.org/packages/release/bioc/html/S4Vectors.html)
  の `Rle` に対応する `integer_rle` を返す。
- `rle values` で整数列を圧縮する。`runs values lengths` は長さ 0 を除き、隣り合う同じ値をまとめる。
  `run_id` は走の番号、`run_at` は値、`window_runs` は指定部分、`sum_runs` は総和を返す。
  `decode_runs` は全体を展開する。非常に長い列では先に窓を選ぶ。
  [数値列、真偽値、ラベルの圧縮](vectors.md)では長さが同じ複数の列を区間単位で扱える。

## 照合範囲

[HDF5 の直接入出力と処理系の検査](../../notes/verification/2026-12-24-native-hdf5.md)には、
HDF5 からの PCA と R・NumPy との照合、ブロックのコピーにかかった時間、
`fold` の初期値と `Display` の検査を記した。

[欠損のある表から近傍探索までの検査](../../notes/verification/2026-12-24-bioc-observed.md)に、
R・Python との照合、k-d 木と全探索の速度、HDF5 の変換、処理系ごとの結果をまとめた。
[一連の実行例](files.md#欠損のある地点を主成分得点で照合する)では、列の順序が違う
2 枚の表から、各地点の観測数と最も近い基準点までの距離を出力する。

[圧縮列・注釈・主成分の検査](../../notes/verification/2026-12-26-bioc-matrix-pca.md)に、
公開名の数え方、R と比較した入力、囲み線に同じ頂点が繰り返し現れる場合の違いをまとめた。
[群の分割と比較の検査](../../notes/verification/2026-12-27-bioc-clusters.md)には、
近傍の境界、グラフの分割や混合モデルで R と違いが出た例、主座標の投影誤差と
[実行手順](../../notes/verification/2026-12-27-bioc-clusters.md#最終版の検査)を記した。
[ガイドの検査](../../tools/bioc/check_guide.py)では、公開名がそろっているかを調べ、
掲載したコードを実行して出力例と照合する。
[メソッドの検査](../../tools/bioc/check_methods.py)では同じ入力に対し、
メソッドでの呼び出しと関数での呼び出し、または小さな表から直接求めた結果を比較する。
配列・疎行列・遅延行列の同名メソッド、任意の `MatrixSource` で使える既定の実装、
ファイルの読み出しと作図も含む。標準ライブラリを同梱した CLI でリポジトリのルートから実行する。

```sh
out=${CARGO_TARGET_DIR:-target}
python3 -B tools/bioc/check_guide.py "$out/release/yuami"
python3 -B tools/bioc/check_methods.py "$out/release/yuami"
```

`compressed_matrix` と `pca_result` の要約には各型の `impl Display` を使う。
標準表示を持たない構造体は必要な項目を選んで表示する。
小さい実験 `e` や圧縮行列 `m` の内部も見たいときは、`say: {value:e}` や
`say: {value:m}` の形でレコードの一部として表示できる。
大きな行列なら `e.experiment_size` や `m.block [0] [0]` のように範囲を決めて調べる。

[行列入出力の検査](../../notes/verification/2026-12-23-bioc-exchange.md)に、部分行列、分割出力、コピーと外部形式の照合をまとめた。
[統計ライブラリ全体の照合](../../notes/verification/2026-12-23-bioc-library.md)には、重みと欠損、整数区間、標本抽出を含めた検査とコピー数を記した。
[ファイル PCA の統合検査](../../notes/verification/2026-12-23-bioc-integrated.md)には、前の版でのビルド、数値照合、Playground と Lean の検査の実行方法と範囲をまとめた。
[最初の検査記録](../../notes/verification/2026-12-23-bioc-pcatools.md)に、比較に使った R パッケージと
数値の許容誤差、配列の計測条件、Lean で検査した性質を記した。
[空リストと疎行列の検査](../../notes/verification/2026-12-23-fold-sparse-bioc.md)には追加の照合方法を記した。
[疎行列の分解・積・近似法](../../notes/verification/2026-12-23-sparse-decompositions.md)には
寄与率の誤差を調べた入力と処理時間の比較がある。
[ファイル入力の検査](../../notes/verification/2026-12-23-streaming-bioc.md)には、
分割幅、注釈と ID、再予測、数値行の一時保存と当時の `fold` の制約をまとめた。
[実装](../../lib/std/bioc.yu)は公開の構築関数で形状や ID を検査する。
構造体を直接作る場合、その検査は働かない。
