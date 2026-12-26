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
と、配布ソースで照合した 2.22.4 と 2.26.0 の公開名に対応する入口を示す。
行列の格納形式に合わせて `pca_array`、`pca_source`、`assay_pca` も使える。
作図は `std::mark::pcatools` の `picture` を使う。R の全引数、描画テーマ、乱数列の再現は範囲に含めない。

| R の公開名 | Yulang の関数・型 | 計算・表示の範囲 |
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
| `geom_encircle` | `geom_encircle` | 2.26.0 の囲み線の設定を作る |
| `GeomEncircle` | `encircle_layer` | 2.26.0 の描画用オブジェクトに対応する YuMark の設定型 |

[公開名の照合](../../tools/bioc/check_exports.py)と
[数値の比較](../../tools/bioc/compare.py)は別々に実行できる。
前者は R にインストールした版を調べる。インストールせずに配布ソース中の
明示的な `export` を調べる場合は次のように二つのアーカイブを指定する。

```sh
python3 -B tools/bioc/check_exports.py --sources MatrixGenerics_1.26.0.tar.gz PCAtools_2.26.0.tar.gz
```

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
| `fit.loading_map [0,1,2] 5` | 選んだ 3 軸で上位 5 項目をそろえ、符号付きの負荷量を表示 |
| `fit.contribution_plot [0,1,2] 5` | 軸ごとに負荷量の二乗の内訳と、上位 5 項目の合計を表示 |
| `fit.biplot 0 1 3` | PC1 と PC2 の得点。平面上で長い 3 本の負荷量を同じ倍率で表示 |
| `fit.biplot_by 1 0 1 3` | 注釈の第 1 列で色分け |
| `fit.biplot_encircled 1 0 1 3` | 同じ色分けにグループごとの囲み線を追加 |
| `fit.biplot_layer (geom_encircle {}) 1 (just 2) 0 1 0` | 色と囲み線を第 1 列、記号を第 2 列で決める。記号を固定するなら `nil` |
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

### 同じ項目を複数の軸で比べる

`loading_profile ids n fit` は、選んだ軸で各項目の負荷量を二乗して足し、大きい順に
`n` 項目を取る。等しいときは入力順を保つ。軸の指定は空にできず、重複も許さない。
`features` と `indices` は項目名とフィルター前の行位置、`components` と `percent` は
指定した順の成分名と寄与率になる。`loadings` は選んだ項目が行、成分が列の表になる。

`contributions` の各列は、その軸で各負荷量の二乗を**学習に残った全項目**の二乗和で割った百分率。
`covered` は列ごとに表示分だけを足した百分率になる。表示数を減らしても再正規化しない。
これに対して `percent` の分母は学習に使った行列の全分散である。

```yulang
use std::bioc::*
use std::bioc::pcatools::*
my x = summarized ["blank","b","a","c"] ["m","n","o","p"] [[1,1,1,1],[-1,1,0,0],[0,0,-2,2],[1,-1,0,0]]
my fit = assay_pca(remove_var=just 0.25,rank=just 2,0,x)
my rows = fit.loading_profile [1,0] 2
say rows.components
say rows.features
say rows.indices
say rows.contributions
say rows.covered
```
```text
[PC2, PC1]
[a, b]
[2, 1]
[[0.0, 100.0], [50.0, 0.0]]
[50.0, 100.0]
```

[部屋の響きを比べる例](../yumark_statistics/pcatools_profile.yu)で、
[得点図](../yumark_statistics/pcatools_profile-1.png)と
[負荷量・内訳](../yumark_statistics/pcatools_profile-2.png)を同じ結果から作る。

### 曲線で群を囲む

`geom_encircle {}` は既定値を持つ `encircle_layer` を作る。
`geom_encircle(s_shape=0.65, expand=0.032)` のように一部の値だけを変えられる。
`biplot_layer layer hue symbol x y n fit` は色のグループごとに囲みを作り、
点と線が表示範囲に収まるよう両軸を同じ倍率で拡縮する。記号を変えても囲むグループは変わらない。

| 設定 | 既定値 | 意味 |
| --- | --- | --- |
| `s_shape` | `0.5` | 0 以上 2 以下。1 で直線。1 未満で制御点を通り、1 を超えると角を丸める |
| `s_open` | `false` | `true` で始点と終点を結ばず、両端を固定する |
| `expand` | `0.05` | パネルの短辺に対する外向きの余白。0 以上 |
| `spread` | `0.1` | 凸包が 1 点か 2 点のときに各軸の長さに対して取る幅。正の値 |

`encircle_controls size points layer` は描画座標の点列から凸包を取り、
全入力点の平均から外側へ制御点をずらす。重複点も平均に含む。
1 点ならその周りに、一直線上なら両端と平均位置の両脇に頂点を置く。
凸包の頂点が 3 個以上なら、その頂点だけの平均から右へ引いた半直線を時計回りに
横切った直後の頂点から始める。開いた線の切れ目は、ここで決まる。
内側の点や重複点は切れ目を変えず、余白を計算する平均には含まれる。
`size` はパネルの幅と高さを格納した `point`。下向きが正の描画座標を使う。
`encircle_path size points layer` は `paint` に渡せる `shape` を返す。

```yulang
use std::mark::drawing::*
use std::mark::pcatools::*
my layer = geom_encircle(s_shape=1,expand=0,spread=0.25)
my panel = pt 20 10
my dots = [pt 2 5,pt 12 5,pt 10 5]
say: (layer.encircle_controls panel dots).map: \p -> [p.x,p.y]
say: (layer.encircle_path panel dots).steps.map: \s -> s.command
```
```text
[[2.0, 5.0], [8.0, 7.5], [12.0, 5.0], [8.0, 2.5]]
[M, L, L, L, Z]
```

PCAtools 2.26.0 と同様に `s_shape - 1` を
[X スプライン](https://www.stat.auckland.ac.nz/~paul/Reports/VWline/offset-xspline/offset-xspline.html)
の形状パラメーターに使う。曲線は区間ごとに 32 分割して描く。
[R の grid](https://stat.ethz.ch/R-manual/R-devel/library/grid/html/grid.xspline.html)
とは標本点の取り方が異なる。始点は R 4.5.2 で照合した。
[`chull` の仕様](https://stat.ethz.ch/R-manual/R-devel/library/grDevices/html/chull.html)
が定めるのは時計回りの順序までで、他の版でも同じ位置に切れ目が来るとは限らない。
重なった点については、R 4.5.2 で同じ頂点が複数回現れる入力がある。
Yulang は凸包に 1 頂点だけを置くため、曲線の形や切れ目が変わる場合がある。
線の形によっては点が外側に出る。常に全点を含む境界が必要なら `encircle` を使う。
ggplot2 のレイヤー合成、属性の評価、座標変換には依存しない。

[囲み線の検査](../../tools/bioc/check_encircle.py)では、制御点の座標と、各曲線の標本点から
相手の折れ線までの距離を両方向で比較する。R の `chull` と `grid` で計算する場合と、
PCAtools 2.26.0 の描画用オブジェクトから座標を得る場合の二通りがある。
`--hulls` を付けると、開いた線の頂点を 128 組で比較し、重複点による違いを別に報告する。

```sh
out=${CARGO_TARGET_DIR:-target}
python3 -B tools/bioc/check_encircle.py "$out/release/yulang"
python3 -B tools/bioc/check_encircle.py "$out/release/yulang" --pcatools --hulls
```
