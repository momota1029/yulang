# PCAtools の流れで主成分分析を行う

[実行例](pcatools.yu)は測定項目を行、地点を列に置く。R の
[PCAtools](https://bioconductor.org/packages/release/bioc/html/PCAtools.html)
と同じ向きで、サンプル数より特徴量数が多い行列も扱える。
[公式の使用例](https://bioconductor.org/packages/release/bioc/vignettes/PCAtools/inst/doc/PCAtools.html)
での `PC1` は、Yulang で成分を選ぶときの位置 `0` に当たる。

```yulang
use std::bioc::pcatools::*

my m: array (array float) = [[-1,1,0,0],[0,0,-2,2]]
my fit = pca_array(rank=just 1, m)
say fit.components
say fit.variance
say fit.rotated
say fit.loadings
```

この例の寄与率は `[80.0]`。1 成分だけ返した場合も、分母はフィルターを通った行列の全成分の分散和になる。
得点 `rotated` は **4 サンプル × 1 成分**、負荷量 `loadings` は **2 特徴量 × 1 成分**。
得点の空間で近いサンプルを探すには[近傍探索](neighbors.md)を使う。

## R の関数名から探す

[PCAtools のマニュアル](https://bioconductor.org/packages/release/bioc/manuals/PCAtools/man/PCAtools.pdf)
と、手元で照合した 2.22.4 の公開名に対応する入口を示す。
行列の格納形式に合わせて `pca_array`、`pca_source`、`assay_pca` も使える。
作図は `std::mark::pcatools` の `picture` を使う。R の全引数、描画テーマ、乱数列の再現は範囲に含めない。

| R の公開関数 | Yulang の関数 | 計算・表示の範囲 |
| --- | --- | --- |
| `pca` | `pca_tools` | 特徴量が行の行列で学習する |
| `getComponents` | `get_components` | 指定した順の成分名 |
| `getVars` | `get_vars` | 指定した成分の寄与率 |
| `getLoadings` | `get_loadings` | 指定した成分の負荷量 |
| `findElbowPoint` | `find_elbow_point` | 寄与率の折れ曲がり |
| `chooseMarchenkoPastur` | `choose_marchenko_pastur` | 雑音分散を指定したしきい値と成分数 |
| `chooseGavishDonoho` | `choose_gavish_donoho` | 雑音分散を指定したしきい値と成分数 |
| `parallelPCA` | `parallel_pca` | 特徴量ごとの並べ替えによる平行分析 |
| `screeplot` | `screeplot` | 寄与率と累積寄与率 |
| `plotloadings` | `plot_loadings` | 絶対負荷量の上位 |
| `biplot` | `biplot` | 得点と負荷量の矢印 |
| `pairsplot` | `pairsplot` | 指定した成分の組ごとの表示 |
| `eigencorplot` | `eigencorplot` | 成分と注釈の相関 |

[公開名の照合](../../tools/bioc/check_exports.py)と
[数値の比較](../../tools/bioc/compare.py)は別々に実行できる。

## 入力と前処理

| 入力 | 呼び出し |
| --- | --- |
| 通常の数値行列 | `pca_tools(m)` または `m.pca_tools` |
| サンプルが行の数値行列 | `pca_tools(transposed=true, m)` |
| `array (array float)` | `pca_array(m)` |
| [疎行列](sparse.md)、[遅延行列](sources.md)、自作の `MatrixSource` | `pca_source(m)` または `m.pca_source` |
| [特徴量の ID を含むファイル](files.md#特徴量が行のファイル) | `pca_feature_file(file)`、`annotated_feature_pca(rows,cols,file)` |
| 同じ入力に行と列の注釈を付ける場合 | `annotated_pca(rows,cols,m)` |
| [実験](README.md)の測定行列 | `e.assay_pca 0` または `assay_pca(scale=true, 0, e)` |

`PrincipalComponents` が `pca_tools`、`pca_source`、`assay_pca` のメソッドを提供する。
オプションを変えるときは関数を呼ぶ。既存の [`std::stats::multivariate`](../stats/README.md)
の `pca` は行が観測で、`explained_ratio` は 1 を全体とする比率。こちらの `variance` は百分率。

- `center=true` が既定。各特徴量の平均を引く。平均は基準値 `origins` とその差分の平均 `offsets` に分けて保持する。
- `scale=true` なら各行を 2 乗和 / (サンプル数 − 1) の平方根で割る。中心化した場合は標本標準偏差。
  既定は `false`。標準化する行で尺度が 0 になる場合は停止する。
- `remove_var=just 0.2` は標準化前のばらつきの大きい順に上位 80% を残す。
  残す数は切り捨て、最低 1。`center=false` では原点からの 2 乗和で順位を付ける。
  同順位は入力順。省略すると元の順のまま、`just 0.0` は並べ替えて全行を残す。
- `rank=just 2` は先頭 2 成分を返す。省略時は残した特徴量数とサンプル数の小さい方。
  数値的に分散 0 の成分も含み得る。
- 有限値の長方形行列、1 特徴量以上、2 サンプル以上を使う。前処理後の全成分の分散和は正である必要がある。
  欠測した測定値は[欠測処理](../stats/preparation.md)で先に扱う。

先頭の少数成分でよく、近似を許す場合は [`random_pca_source`、`annotated_random_pca`、
`random_assay_pca`](randomized.md) も同じ `pca_result` を返す。

## 疎行列での学習と ID による射影

[分割読み出し](decomposition.md)でも `pca_tools` と同じ `center`、`scale`、`rank`、
`remove_var` を使える。注釈を省略した `pca_source` は行と列に 0 始まりの位置を文字列で付ける。
`transposed=true` なら行をサンプルとして読む。
`annotated_pca` は行の注釈、列の注釈、行列の順に受け取る。
各表には見出しがあり、先頭列に空でない一意な ID を並べる。

```yulang
use std::bioc::pcatools::*
use std::bioc::sparse::*

my m = sparsify [[-1.0,1.0,0.0,0.0],[0.0,0.0,-2.0,2.0]]
my rows = [["code","unit"],["u","m"],["v","s"]]
my cols = [["id"],["N"],["S"],["E"],["W"]]
my fit = annotated_pca(rank=just 1,block_size=2,rows,cols,m)
my next = sparsify [[5.0,-1.0],[3.0,0.0]]
say fit.variance
say: fit.project_source ["v","u"] next
```

```text
[80.0]
[[5.0], [-1.0]]
```

学習時に `compressed_matrix` を直接渡すと、`remove_var` の順位は暗黙のゼロを含む列集計で決め、
選んだ特徴量を圧縮したまま[分解](decomposition.md)へ渡す。空のサンプルも観測数に含める。

`project_source ids source fit` は入力行の ID を学習済みの `fit.xvars` と照合する。
余分な特徴量があってもよく、必要な行だけを読み出す。必要な ID の欠落、重複、空の ID はエラーになる。
`fit.project_source` と `fit.project_assay` は、どの入口で作った `pca_result` にも使える。

## 結果を取り出す

`pca_result` は成分・サンプル・特徴量の名前と 2 枚の行列をまとめた値。
`xvars` と `yvars` はそれぞれ特徴量 ID とサンプル ID、`kept` は入力中の特徴量の位置。
`feature_data` と `metadata` は対応する注釈表。`sdev` は成分の標準偏差、`eigenvalues` はその 2 乗。
`components` は `PC1` から始まる表示用ラベル。

| R での操作 | Yulang の例 | 結果 |
| --- | --- | --- |
| `getComponents` | `fit.get_components [1,0]` | 指定した順の成分名 |
| `getVars` | `fit.get_vars [0,1]` | 指定成分の寄与率（%） |
| `getLoadings` | `fit.get_loadings [0,1]` | 指定した負荷量の列 |
| `rotated` の列選択 | `fit.get_scores [0,1]` | 指定した得点の列 |
| 負荷量の上位 | `fit.top_loadings 0 3` | 絶対値順の入力位置 `indices`、`names`、符号付き `values` |
| 累積寄与率 | `fit.cumulative_variance` | 先頭からの累計（%） |

負荷量の絶対値が最大の要素を正にそろえる。別の実装と比べるときは得点と負荷量の符号を一緒に見る。
同じ固有値の成分では、複数の軸が張る空間を比較する。

```yulang
use std::bioc::*
use std::bioc::pcatools::*

my training = summarized ["x","y"] ["a","b","c","d"] [[-1,1,0,0],[0,0,-2,2]]
my fit = assay_pca(rank=just 1, 0, training)
my later = summarized ["y","extra","x"] ["e"] [[4],[999],[7]]
say: fit.project_assay 0 later
say: fit.reconstruct.assay_at 0
```

`project_assay` は学習時の ID 順に並べ替えて、学習時の中心・尺度・負荷量で新しいサンプルを射影する。
追加の行は無視し、必要な特徴量が欠けていれば停止する。
`reconstruct_pca fit` または `fit.reconstruct` は残した特徴量の単位と注釈を戻す。
成分を絞った場合はその成分での近似になる。

## 成分数を選ぶ

成分番号の指定は 0 始まりだが、選択規則の戻り値は**個数**。
しきい値を調べるときはまず `rank` を指定せずに当てはめる。

- `find_elbow_point fit.variance`、`fit.elbow` は寄与率の減り方の折れ曲がりを調べる。
  `scree_data` は寄与率・累積値・固有値・折れ曲がりをまとめる。
- `fit.components_for_variance 80.0` は、累積寄与率が 80% 以上になる最小の個数を
  `just n` で返す。指定範囲は 0 から 100 まで。0 なら `just 0` を返す。
  `rank` を絞った場合も全分散を分母に使い、保存した成分だけでは届かなければ
  `nil` を返す。図の丸めた表示を使わず、累積値そのものと比較する。
- `fit.choose_marchenko_pastur noise` と `fit.choose_gavish_donoho noise` の
  `noise` は前処理後の単位での雑音分散。`limit` は分散のしきい値、`n` はこれを超えた成分数（最低 1）。
- `parallel_pca(threshold=0.1, 33, 100, m)` は種 33、反復 100 回の平行分析。
  `parallel_assay_pca(threshold=0.1, 33, 100, 0, e)` は実験の第 0 行列を使う。
  各特徴量内でサンプルを独立に並べ替え、各成分の寄与率が元の値以上だった割合 `proportions` を求める。
  先頭からしきい値以下の成分を数える。`n` は 0 にもなる。
  乱数列は Yulang の `shuffle` に従い、返った `seed` から次の反復を始められる。
- `parallel_selection threshold observed permuted` は既存の反復結果を使う。
  `observed` に元の寄与率、`permuted` に成分 × 反復の行列を渡す。

## 注釈列との相関

```yulang
use std::bioc::*
use std::bioc::pcatools::*
use std::stats::infer::*
use std::stats::adjust::*

my sites = [["id","hour","temp"],["a","2","8"],["b","1","NA"],["c","6","5"],["d","3","7"]]
my e = experiment [["id"],["rate"],["gain"]] sites [[2,1,6,3],[5,7,1,9]]
my fit = e.assay_pca 0
my r = fit.eigencor [0,1] [1,2]
say r.n
say r.present
say r.adjusted
my s = fit.eigencor_by spearman_test benjamini_hochberg [0] [1]
say: s.estimate 0 0
```

`eigencor` は Pearson 相関と Benjamini–Hochberg 補正を使う。`eigencor_by` には検定と補正の関数を渡せる。
`eigen_correlations` の行は成分、列は選んだ数値注釈。`""` と `"NA"` を列ごとに除き、
使えた件数を `n` に記録する。3 件未満、定数、数値的に分散のない成分では `present` が `false` になる。
`estimate i j` はそのセルを `nil` として返す。`estimates`、`p_values`、`adjusted` の数値行列を直接使うときは
`present` を一緒に見る。補正は計算できた全セルを一度に扱う。

## 図を YuMark に置く

[作図例](../yumark_statistics/pcatools.yu)は
[`std::mark::pcatools`](../../lib/std/mark/pcatools.yu) の `PcaGraphics` を使う。
[寄与率・得点と負荷量の見本](../yumark_statistics/pcatools-1.png)と
[散布図行列・相関表の見本](../yumark_statistics/pcatools-2.png)は同じ原稿の 2 ページ。
以下の図は `picture` を返す。PDF と HTML の作り方は[統計図の手引き](../yumark_statistics/README.md)を参照。

| メソッド | 表示 |
| --- | --- |
| `fit.screeplot` | 寄与率の棒と累積寄与率の線 |
| `fit.screeplot_marked 2` | 先頭 2 成分を強調し、個数と累積寄与率を表示 |
| `fit.plot_loadings 0 5` | PC1 の絶対負荷量上位 5 項目を符号付きで表示 |
| `fit.biplot 0 1 3` | PC1 と PC2 の得点。平面上で長い 3 本の負荷量を同じ倍率で表示 |
| `fit.biplot_by 1 0 1 3` | 注釈の第 1 列で色分け |
| `fit.biplot_encircled 1 0 1 3` | 同じ色分けにグループごとの囲み線を追加 |
| `fit.biplot_shaped 1 2 0 1 0` | 注釈の第 1 列で色、第 2 列で形を分けた得点。最後の 0 は矢印なし |
| `fit.pairsplot [0,1,2]` | 各 2 成分の散布図。対角には得点の分布 |
| `fit.pairsplot_by 1 [0,1,2]` | 第 1 列で色分け。対角の棒は各区間の件数を色別に積み上げる |
| `fit.pairsplot_shaped 1 2 [0,1,2]` | 色と形を散布図行列の全パネルで共通にする |
| `fit.eigencorplot [0,1,2] [2,3]` | 注釈との相関と補正後の p 値が 0.05 未満の印 |
| `fit.eigencorplot_by spearman_test holm [0,1] [2,3]` | 検定関数と補正関数を指定して描画 |

[地点と時間帯を重ねる例](../yumark_statistics/pcatools_groups.yu)では、色と形をそれぞれ
注釈に初めて現れた順に割り当てる。形は丸、四角、三角、ひし形、逆三角、十字の順で、
7 番目からは番号を使う。色と形は成分の順序を変えても同じ観測に対応する。

`eigen_heatmap r` で自分で選んだ検定の結果も描ける。`eigen_heatmap_stars r` は補正後の
p 値が 0.05、0.01、0.001 未満のとき、最も厳しい条件に合わせて星を 1、2、3 個付ける。
どちらも計算できなかったセルには横線を表示する。
`encircle padding points` は描画座標で
24 方向から点群を囲む多角形 `shape` を返す。囲みはグループの範囲を示す。信頼領域としては扱わない。
数値だけ欲しい場合は描画モジュールを開かず、`biplot_data` と `pairs_data` を使える。
