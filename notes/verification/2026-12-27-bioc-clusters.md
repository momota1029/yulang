# 近傍グラフの分割、群の比較と集計の検査

基点は `cea46ca41f`。[対象を決めたメモ](../ideas/2026-12-26-bioc-coverage.md)と
[前回の検査](2026-12-26-bioc-matrix-pca.md)に続き、架空の観測を用いた。
[6 地点の集計](../../examples/bioc/clusters.yu)と[18 地点の作図](../../examples/yumark_statistics/pcatools_clusters.yu)が一連の操作の例になる。

## 最終版の範囲

途中で進んだ `origin/main` の変更を取り込み、`f5ab37561a` を基点に検査した。
最初の `cea46ca41f` からこの基点までの 71 コミットで、以下の基点の件数に変化はなかった。
対象とした実装は `586f565534` まで、検査用の入力は `a5f2741ec2` までを含む。

| 範囲 | モジュール | 公開関数 | 構造体と role | メソッド | 異なるメソッド名 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `std::bioc` とその下 | 30 → 39 | 575 → 700 | 66 → 96 | 624 → 748 | 440 → 553 |
| 上記に `std::mark::pcatools` と `std::mark::clusters` を加えたもの | 31 → 41 | 596 → 748 | 68 → 99 | 641 → 792 | 457 → 597 |
| `std::stats` とその下 | 86 → 91 | 1,246 → 1,314 | 148 → 161 | 1,508 → 1,569 | 1,021 → 1,080 |

公開関数は各ファイルで行頭から始まる `pub` 宣言から構造体、role、再公開を除き、
メソッドは本体のある公開宣言を受け手ごとに数えた。表の下 2 行で関数が計 220、
メソッドが計 212 増えた。Yulang 側の操作数であり、R のパッケージ数や移植率とは異なる。
[最終版の検査](#最終版の検査)にビルドと照合の手順を記した。以下の途中段階の件数は当時の検査記録として残す。

## グラフと診断を加えた時点の範囲

| 対象 | 基点 | 今回 |
| --- | ---: | ---: |
| `std::bioc` とその下の公開関数 | 575 | 622 |
| PCA と群の作図を含むモジュール数 | 31 | 34 |
| 作図を含む公開関数 | 596 | 651 |
| 作図を含む構造体と role | 68 | 77 |
| 受け手ごとに数えたメソッド | 641 | 692 |
| 同じ名前をまとめたメソッド | 457 | 507 |

[ガイド](../../tools/bioc/check_guide.py)は各モジュールのトップレベルの `pub` を調べる。
全関数を同時に取り込み、[メソッド](../../tools/bioc/check_methods.py)は宣言元ごとに
関数呼び出しや直接計算と照合した。件数は Yulang 側の操作である。
R の引数やオブジェクトがそのまま使えることや、パッケージ全体の移植を意味しない。

## 分割の検査

- [全列挙](../../tools/bioc/check_communities.py)では 4 頂点の無向単純グラフ 64 通りと
  集合分割 15 通りを作った。元の辺リストから連結成分、群に縮約した隣接行列、
  解像度 0、1、2.5 のモジュラリティを求め、Louvain 法の各段階を元の頂点上で採点した。
  群を一つ減らせる 14 分割について全候補と比較した 2,688 回の併合では、
  選んだ 2 群をまとめた得点が最大値と一致した。同点の併合先は複数あり得る。
- [R の入力](../../tools/bioc/reference_clusters.R)と[比較器](../../tools/bioc/compare_clusters.py)では
  5 個の重み付きグラフを `igraph` 2.1.4 と `bluster` 1.16.0 に渡した。
  4 種類の解像度での得点と、解像度 1 での群ごとの辺の重み、期待値、寄与、比を比較した。
  51 段階の得点と 5 回の併合も別に計算した。大きさの異なる二つの密な部分を弱い辺で結んだ例で
  `cluster_louvain`、`mergeCommunities` の所属を照合した。
- 頂点を入力順に訪ねるので、[igraph](https://r.igraph.org/reference/cluster_louvain.html)
  と個々の所属が常に一致するとは限らない。辺がないグラフの得点は 0 にした。
  `merge_communities` は得点が下がっても指定の群数まで併合する。
  [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_communities.rs)では
  方向、孤立点、自己ループ、対称性、重みの倍率、無効な入力も調べた。

## 点ごとの診断と照合上の違い

5 組の座標とラベルから 215 個の出力を比較した。各出力にはベクトルや行列も含む。
[bluster](https://www.bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf)
の値と R で直接計算した値の両方を使った。整数の添字は一致を求め、実数の許容差は
[共通の比較器](../../tools/bioc/compare.py)の相対 `2e-10`、絶対 `2e-12` を使う。

- `clusterRMSD` の分散に対応する値は、1 点しかない群では `nil` とした。
  二乗和を直接返すときは 0。`approxSilhouette` と同じく自分自身を含めた距離の二乗平均平方根を使う。
  両方の距離が 0 なら幅は 0 とした。`1e16` 近くの幅 2 の差と
  `1e200` 程度の座標の距離も[別に検査した](../../crates/yu-core/tests/script_stats/bioc_bluster.rs)。
- `neighborPurity` の照合で、BiocNeighbors 2.0.1 の探索結果と閉球に 1 組の差があった。
  半径と距離はどちらも `1.2362346303517011` だったが、半径を二乗すると
  `1.5282760612808071`、座標差の二乗和は `1.5282760612808075` となった。
  Yulang の既存の半径検索は距離が半径以下の点を含む。R で閉球を直接作り、
  人数の逆数、均等、点ごとに与えた重みの 3 通りで比較した。
  さらに、R が選んだ点集合を再現する半径でも `neighborPurity` の値と照合した。
- `linkClustersMatrix` の分母を和集合・小さい群・大きい群の件数とした重み、
  `nestedClusters` の対応割合、`pairwiseRand` の調整あり・なしの分子、分母、比と全体の指数を比較した。
  群の順は初出順にそろえ、分母が 0 の比は `nil` にした。
  `compareClusterings` の対角は自己比較を直接求めてから照合した。
- [集計](../../tools/bioc/compare_series.py)では累積値、階差、度数、群別集計など
  408 個の結果を MatrixGenerics 1.18.1 と比較した。位置の検査を含む圧縮列の階差 66 件も一致した。
  疎行列の群別集計では、暗黙の 0 と合計の打ち消し、10 億行の少数の格納値を含む。

## グラフと診断を加えた時点の実行と作図

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` を実行。
  リリース版の `script_stats` は 526 件が通った。ガイド 96 件のうち 11 件はローカルファイルを使う。
- [図の検査](../../tools/stats/check_figures.py)は関数とメソッドで図の寸法と描画命令を照合し、
  8 原稿の PDF と HTML を検査した。通行量の例では群をまたぐ辺、点の名前と幅・純度の対応、
  5 本の帯の両端と地点数を確認した。A4 で 2 ページ、図は 4 点。
- ホストのファイルを使わない 289 入力で、リリース版 CLI と
  [Wasm の初回・再実行](../../tools/stats/compare-wasm.mjs)の出力が一致した。
  内訳はガイド 85 本、メソッドの組 54 本、群の照合 10 本、全列挙 1 本、
  集計・グラフ・近傍・疎行列・行列の読み出し・要約・従来の比較器を合わせて 139 本。
- [Lean の計算](../../lean/Yulang/BiocClusters.lean)では、辺の重みをまとめる条件、
  群を移るときの得点差の式、重心を使う二乗和の式、組数と投票の集計などを扱った。
  `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の実行例 24 本を実行した。
  新しい 9 補題の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。
  正確な算術や入力について仮定した補題である。浮動小数点の誤差、最適性、Yulang の実装全体との対応は未証明。

次のコマンドはリポジトリのルートで、`syntax,pdf` を含む CLI と `math_pdf` をビルドした後に使う。
R の比較には `bluster`、`BiocNeighbors`、`igraph`、`jsonlite` を使う。

```sh
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
python3 -B tools/bioc/check_communities.py "$cli"
python3 -B tools/bioc/compare_clusters.py "$cli"
python3 -B tools/bioc/check_guide.py "$cli"
python3 -B tools/bioc/check_methods.py "$cli"
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
```

## 再標本化による安定性

`3e14f3eb50` に [`std::bioc::stability`](../../lib/std/bioc/stability.yu) を加えた。
ここまでの対象は 35 モジュール、公開関数 661 個、構造体と role は 79 個。
設定の列、行位置の列、乱数の種をそれぞれ渡す[例](../../examples/bioc/stability.md)を用意した。

- [R の比較用データ](../../tools/bioc/reference_stability.R)では
  `bluster` 1.16.0 の `bootstrapStability` が選んだ観測の位置を記録した。
  R の行抽出と転置後の列抽出が同じ順であることも調べた。
  [比較器](../../tools/bioc/compare_stability.py)はその位置で Yulang の座標と群を選択し、
  9 地点で 24 回、17 地点で 21 回、調整 Rand 指数の中央値と通常の Rand 指数の平均を照合した。
  各組の有効回数、分割全体の各回の指数、その代表値も比較した。
  R の乱数と Yulang の乱数の一致は仮定しない。
- 元の群が抽出されなかった場合、群の初出順が逆の場合、同じ地点だけを選んだ場合は
  [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_stability.rs)でも検査した。
  全体の調整 Rand 指数の分母が 0 の同一分割については R で `NaN` となる例がある。
  Yulang は `adjusted_rand_score` と同じく 1 とする。各組の未定義の比は集計に入れない。
- 両方の座標列で Ward 法の 2、3、4 群を R の `hclust` と `cutree` に照合した。
  Yulang の復元抽出では同じ種で 3 回と続きの 5 回をつないだ場合、8 回まとめた場合、
  群ごとの集計を省いた場合で、次の種と各回の一致度を調べた。
- [追加の Lean 補題](../../lean/Yulang/BiocClusters.lean)では、行と群を同じ添字で選択すること、
  群の組を格納するときに添字が順序によらず、範囲に収まり、異なる組で重ならないことを確認した。

`python3 -B tools/bioc/compare_stability.py "$cli"` で R と照合できる。

## PAM と CLARA による代表点の選択

`28156add0d` に [`std::stats::medoids`](../../lib/std/stats/medoids.yu) の公開関数 10 個、
`Clustering` の 9 メソッド、`medoid_fit` の `medoid_values` を加えた。
[9 駅の例](../../examples/stats/medoids.md)では PAM と CLARA が同じ 3 駅を選び、
PAM による分割を復元抽出して比較した 12 回のうち 10 回で調整 Rand 指数が 1 になった。

- [R](../../tools/bioc/reference_medoids.R) の `cluster` 2.1.8.2 と `bluster` 1.16.0 による
  4 種類の座標について、通常の PAM、初期位置を指定した PAM、マンハッタン距離での PAM、
  全行を使う CLARA、標本を 1 回抽出した CLARA の計 20 件を[照合](../../tools/bioc/compare_medoids.py)した。
  `PamParam` と `ClaraParam` の `clusterRows` での結果も含む。標本を 1 回抽出する例は
  `pamLike=TRUE` を指定し、R が選んだ行を Yulang に渡した。
- 同じ 4 種類について、毎回全候補の費用を計算し直した結果と入れ替え履歴 8 件を比較した。
  種を指定する CLARA は、既に選んだ代表点を候補から取り除いた配列を作って抽出する場合と
  20 回分の平均距離、次の種、採用した標本、代表点を照合した。R の乱数列は再現しない。
- [全列挙](../../tools/bioc/check_medoids.py)は 4 点の 6 組に 0、1、2 のいずれかを置く
  全 729 通りについて、1～4 群と代表点の初期位置を固定した 2 群を調べた。
  3,645 件で代表点、割り当て、群の大きさ、距離、平均距離の履歴が一致した。交換は計 350 回。
  三角不等式の成否を問わず、同じ位置に複数の代表点があるときは各点が自身の群に入る。
- [回帰テスト](../../crates/yu-core/tests/script_stats/medoids.rs)で距離の評価回数を計数した。
  20 点から 2 点を選ぶ PAM で 190 回、2 点に固定する割り当てで 38 回。
  5 点ずつ 3 回選ぶ CLARA で `3 × (10 + 38) = 144` 回だった。実行時間の比較は行っていない。
- [Lean](../../lean/Yulang/StatisticsClustering.lean) の `medoid_swap` は最小値と
  その点を除いたときの最小値を仮定して交換後の最小値を扱う。`medoid_total` は基準費用と
  補正の和への分解、`skip_reserved` と `skip_strict` は予約した位置を一つ飛ばす写像を扱う。
  浮動小数点の丸めや反復後の大域的最適性は対象外である。

`std::stats::distance` の `distance_space {size:2,metric:f}` を直接組み立てる場合、
`my f i j = if i < j: 1.0 else: 2.0` で `Unsupported(TypeExpression)` を再現した。
`my f(i:int,j:int) = if i < j: 1.0 else: 2.0` なら同じ式で `distance s 0 1` が 1 を返す。
外側の変数を更新する関数をこのフィールドに直接渡す例は型注釈を付けても失敗する。
PAM の追加前後の両方で確かめた。観測の行を引数に取る `with_metric` と、
独自の型に `Dissimilarity` を実装する方法はそれぞれ回帰テストで検査した。
関数フィールドの推論や効果の規則に変更はない。

この制約に対して、後から [`indexed_distances`](../../examples/stats/clustering.md#自作の距離を渡す)
を追加した。型を省いた名前付きの距離関数、外の表を参照する関数、呼び出し回数を記録する
関数を渡して[検査した](../../crates/yu-core/tests/script_stats/clustering.rs)。
10 億点のうち 3 点を選んで主座標分析を行うときに 3 回、さらに 2 点の投影に 6 回だけ
距離関数を呼んだ。これはライブラリの構築関数で扱える範囲であり、上記の直接の構造体式の
制約は残る。Lean の `indexed_diag` と `indexed_pair` は自然数値の距離源について
対角の値と、交換した添字が範囲内の同じ上三角の組を選ぶことを扱う。

```sh
python3 -B tools/bioc/compare_medoids.py "$cli"
python3 -B tools/bioc/check_medoids.py "$cli"
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
"$cli" run examples/stats/medoids.yu
```

## 複数の分割と重心の再分割

[`std::bioc::ensemble`](../../lib/std/bioc/ensemble.yu) の比較に用いたのは
[bluster](https://www.bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf) 1.16.0。
`python3 -B tools/bioc/compare_ensemble.py "$cli"` で [R の入力](../../tools/bioc/reference_ensemble.R)を作って
[比較](../../tools/bioc/compare_ensemble.py)する。

- `linkClustersMatrix` に対する 2 分割の照合に加え、1～5 通りの分割から `linkClusters` で作った
  グラフ 5 個の 207 辺について、和集合、小さい群、大きい群を分母にした 3 種類の重みを照合した。
  R の頂点名に対応する分割番号と元の群番号を使い、順序をそろえた。重複した分割と負の群番号も含む。
- 投票は Yulang で加えた操作である。指定したラベルと Louvain 法の所属の両方について、
  観測ごとに各分割を走査して最多票数と単独の勝者の有無を Python で計算し直した。
  同票、1 分割だけの場合、512 個の単独群を 3 通りに符号化した場合を[回帰テスト](../../crates/yu-core/tests/script_stats/bioc_ensemble.rs)に含めた。
- `TwoStepParam` の照合では 17、32、23 行の合成座標を Ward 法で分け、重心を最長距離法で分けた。
  両段階の所属、重心、元の行順に戻した結果を比較した。1 段目のラベルを渡した疎行列でも重心と
  最終結果を比べた。`two_step_clusters` は 2 個の関数を受け取り、R の既定の手法や設定は自動で選ばない。
- [Lean](../../lean/Yulang/BiocClusters.lean) の `offset_order`、`mirror_shared` は頂点のブロックの順と
  共有する観測の対称性を表す。`vote_at`、`two_step` は行の参照と、最初に同じ群なら 2 段目でも
  同じ群になることを扱う。多数決やグラフ分割全体の正しさはこれらの補題の範囲外である。

## 直径から作る階層と各葉の高さ

[階層クラスタリング](../../examples/stats/clustering.md)に DIANA と葉の順序、高さ、深さ、階層の係数を加えた。
階層の係数は各葉が合流する高さを根の高さで割り、1 から引いた値の平均である。
根の高さが 0 のとき R では `NaN` となり、Yulang は `nil` を返す。

- [R の入力](../../tools/bioc/reference_hierarchy.R)は、9、12、21、34、15 行の合成座標である。
  ユークリッド距離とマンハッタン距離の [DIANA](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/diana.html) と
  平均距離法の [AGNES](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/agnes.object.html) を
  [照合](../../tools/bioc/compare_hierarchy.py)した。`cluster` 2.1.8.2 で 15 本の木の高さ、各葉の高さと深さ、
  係数、2,934 組の点が合流する高さと 60 件の切り分けを調べた。DIANA では葉の順と途中停止も比較した。
  `bluster` 1.16.0 の `DianaParam` と `AgnesParam` で同じ 5 組を分けた計 10 件も一致した。
- 9 行の例では、最初に取り出した 1 点が最遠の組に含まれず、残った群にも元と同じ直径が現れた。
  分割の履歴を逆転するだけでは R と 2 群の所属が異なった。
  [R の木の組み立て](https://github.com/cran/cluster/blob/master/src/twins.c)を調べ、
  葉の間の高さを用いて、同じ高さでは右から併合するようにした。途中停止では切り分ける高さまでの
  全分割を処理し、高さが同じ境界を左から必要な数だけ残す。すべての距離が異なる 4 行の例を
  [回帰テスト](../../crates/yu-core/tests/script_stats/clustering.rs)に加えた。
- [4 点の全列挙](../../tools/bioc/check_hierarchy.py)では 6 組に距離 0、1、2 を与えた 729 通りを扱った。
  Python で各候補の平均を分数で求め直し、再帰的な分割から独立に葉順と高さを計算した。
  729 本の木、2,916 件の切り分け、1,458 件の途中停止で一致した。R のすべての同順位や丸めを網羅する検査ではない。
- [Lean](../../lean/Yulang/StatisticsClustering.lean) の `split_move`、`split_difference` は
  距離の和の移し替えと平均の差の分母を払った式を扱う。`gap_order`、`joined_ends`、
  `gap_count`、`leaf_range` は同じ高さでの整列順、隣接区間の端、境界の個数と子の範囲を扱う。

```sh
python3 -B tools/bioc/compare_hierarchy.py "$cli"
python3 -B tools/bioc/check_hierarchy.py "$cli"
```

## 行と列の木を同じ表に使う

- [二つの軸の例](../../examples/bioc/heatmaps.md)では、元の軸の番号と ID の対応を保つ。
  [R との比較](../../tools/bioc/compare_hierarchy.py)は上記の 5 組について、
  `diana(x)` と `diana(t(x))` の葉の順で `x` を取り出した。両軸の順 10 件と 296 マスを照合した。
- [行列のテスト](../../crates/yu-core/tests/script_stats/bioc_ensemble.rs)は
  4 行 3 列の読み出しを数える。二つの木を渡すと並べる時点では 0 回、そこから 2 マスを取ると 2 回。
  両軸を新しく分ける場合は 12 回で、並べ替えた全体を表示しても元の読み手は呼び直されない。
  新しく分ける場合と作図時には、表示する行列全体の記憶域が必要になる。
- [図のテスト](../../crates/yu-core/tests/script_stats/bioc_cluster_graphics.rs)に
  高さがすべて 0 の木、単一のマス、`1.0e-320` と `1.0e308`、色の打ち切り、軸の不整合を加えた。
  [9 地点の原稿](../../examples/yumark_statistics/clustered_matrix.yu)は A4 で 1 ページ、図は 2 点。
  [SVG の検査](../../tools/stats/check_figures.py)では葉の位置、群番号、両軸のラベル、
  54 マスの位置と数値、凡例との色の対応を調べた。`8` と `9` は同じ背景色で異なる数値を表示する。
- [Lean](../../lean/Yulang/BiocClusters.lean)の `original_cell` は、元の位置に戻す写像が
  行と列でそれぞれ右逆になっていれば、対応する元の ID と値を取り出せることを示す。
  `transpose_cell` は転置時の軸と ID の対応を記述する。描画器や Yulang 実装全体の検証は含まない。

## ミニバッチ k-means

- [比較器](../../tools/bioc/compare_minibatch.py)は NumPy 2.3.5 で全距離を取り直して
  k-means++ の選択を調べる。初期中心と各回の行番号をそろえて scikit-learn 1.10.0 の
  [MiniBatchKMeans.partial_fit](https://scikit-learn.org/stable/modules/generated/sklearn.cluster.MiniBatchKMeans.html)
  に渡した。再配置は無効とした。全行が等しい例を含む初期化 7 件、
  復元抽出と順次読み出しで計 53 バッチの学習、最終的な中心・所属と平方和を照合した。
  [bluster](https://bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf) の
  `MbkmeansParam` が呼ぶ R の `mbkmeans` との直接比較は行っていない。
- [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_minibatch.rs)で 10 億行 2 列を
  宣言する遅延行列を作った。初期中心を与え、1 回 7 行の抽出を 3 回で 42 マス、追加 2 回で
  累計 70 マスを読んだ。5 回をまとめた場合と結果が一致した。これは読み手を呼ぶ回数の検査であり、
  10 億行の走査時間を測ったものではない。全行の採点や複数中心の初期化には別途走査が要る。
- [Lean](../../lean/Yulang/BiocPrototypes.lean) では `mean_step` が件数に応じた
  中心更新と合計の関係、`opposite_sign_step` が補間の二つの式、`collect_append` が割り当て固定時の
  件数と合計の加法性、`rescaled_weights` が同じ尺度で距離を割るときの二乗の比例を扱う。
  実数を有限値に丸めた後の距離の順序や学習結果の最適性を保証するものではない。

```sh
python3 -B tools/bioc/compare_minibatch.py "$cli"
"$cli" run examples/bioc/files/minibatch.yu
```

## アフィニティ伝播

- [R の入力](../../tools/bioc/reference_affinity.R)は、7〜16 行の 6 表で
  [apcluster](https://cran.r-project.org/web/packages/apcluster/apcluster.pdf) 1.4.14 を
  `nonoise=TRUE`、減衰率 0.75、候補の安定を 12 回、上限 220 回として実行した。
  4 表は共通の選好度、2 表は行ごとに異なる選好度を使った。反復回数、最終的な代表の元の行番号、
  群の大きさと所属、各行に対応する代表、データと選好度の得点とその合計を照合した。
- [比較器](../../tools/bioc/compare_affinity.py)は、
  [各メッセージの定義](https://scikit-learn.org/stable/modules/clustering.html#affinity-propagation)から
  競合相手との最大値と他の行からの正の寄与を計算し直す。非対称、同点を含む 4 行列、
  減衰率 2 通り、1・2・3・5・10 回目の 40 件で、候補集合と判定に使った値が一致した。
  [Lean](../../lean/Yulang/BiocPrototypes.lean)の `competitor`、`remove_request`、
  `fixed_message` は上位 2 件による競合相手の選択、寄与の除外と減衰の不動点を扱う。
- [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_affinity.rs)で全点同一のとき、
  初回の全メッセージが 0 なら `fit = nil` となる。R 側のノイズなしの実行でも代表がない例を確認した。
  乱数で同点を解く場合や上限到達時の出力とは一致を前提にしない。
  最適な分割を保証する手法ではない。

```sh
python3 -B tools/bioc/compare_affinity.py "$cli"
```

## 自己組織化マップ

- [R の入力](../../tools/bioc/reference_som.R)と[比較器](../../tools/bioc/compare_som.py)で、
  [kohonen](https://cran.r-project.org/web/packages/kohonen/kohonen.pdf) 3.0.13 の
  `somgrid` と `unit.distances` に対し、長方形・六角形・端をつないだ場合を含む 10 組の格子を照合した。
  位置は R の左下を Yulang の原点に合わせるため、横 1、縦 1 行分を引いた。
- 同じ初期コードと半径列を使い、7 組について `supersom` の一括更新を 3 回ずつ照合した。
  各回のコード、所属、距離の二乗、量子化誤差、上位 2 区画が隣り合わない割合、件数、
  第 2 列、周囲までの距離の合計、新たな 4 行の所属と二乗距離を比較した。
  オンライン版は同じ 7 組で、入力順に 1 行ずつ更新する Python の実装と比較した。
  R のオンライン版の乱数順や同点時の割り当てとの一致は前提としない。
- [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_som.rs)は端の折り返し、半径 0、
  1 区画と未割り当ての区画、再予測と読み出し回数を調べる。
  [自転車の原稿](../../examples/yumark_statistics/som.yu)は A4 で 1 ページ。
  [作図の検査](../../tools/stats/check_figures.py)は SVG の六角形 48 個の位置、番号、数値を調べる。
- [Lean](../../lean/Yulang/BiocPrototypes.lean) の `grid_index` は格子位置から番号への復元を扱う。
  `neighborhood_total` と `combine_units` は同じ区画に入った点の重み付き和を先に集約する計算、
  `online_residual` は 1 行ごとの更新と残差の関係を扱う。

```sh
python3 -B tools/bioc/compare_som.py "$cli"
```

## 件数の混合モデル

- [架空の利用件数](../../tools/bioc/reference_dmm.R)に対し、R の
  [DirichletMultinomial](https://bioconductor.org/packages/release/bioc/manuals/DirichletMultinomial/man/DirichletMultinomial.pdf)
  1.48.0 が推定した 1、2、3 群の重みと母数を `count_mixture` に渡した。
  [比較器](../../tools/bioc/compare_dmm.py)は最終母数で再計算した各行の所属確率、
  最大の群、対数確率と、R が返した `NLE`、`AIC`、`BIC` を照合する。
  R の値から更新を再開しても群が変わらず、`NLE` が許容差を超えて増えないことを調べた。
- 上記 3 通りと k-means++ で始めた 4 通りを
  [SciPy](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.dirichlet_multinomial.html)
  1.18.1 の確率質量関数、ガンマ密度、ディガンマ関数、トリガンマ関数と照合した。
  7 組の学習後の対数母数に関する勾配は絶対値が最大 `4.7e-8` 未満。
  各行の合計 0、全行で 0 の列、部分和の上限 256 とその次の 257、2,000 件を含む。
  [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_dmm.rs)では 20 億件、
  同点、重み 0、学習の中断と再開、すべての候補が対象外の場合も扱った。
- `laplace` は所属確率を固定した条件付きの近似である。対数母数の群別の負のヘッセ行列と、
  最後の重みを残りの重みで表したときの行列を、NumPy で密行列として構成して比較した。
  学習後の 7 組、R の母数 3 組、重みと平均所属確率が異なる別表 1 組を検査した。
  R の `Laplace` は 1 群で照合した。多群では
  [1.48.0 の配布ソース](https://deb.debian.org/debian/pool/main/r/r-bioc-dirichletmultinomial/r-bioc-dirichletmultinomial_1.48.0.orig.tar.gz)
  の `src/dirichlet_fit_main.c` にある `hessian` の一部で、所属確率と件数の積が条件演算子の
  判定に入る。重みの項は先頭の群を外して足している。Yulang は所属確率を各項に掛け、
  重みの総和を 1 とする制約を全群で扱う。3 群の例で R は約 144.046、Yulang は約 130.176 となる。
- [ディリクレ多項分布の推定](https://tminka.github.io/papers/dirichlet/minka-dirichlet.pdf)を参考に、
  各群の更新では対角行列と階数 1 の項を使う。
  [Lean](../../lean/Yulang/BiocMixtures.lean) では階乗の取り込み、共通の係数、
  0 件、重みの集約、累積度数に対する 1 項の更新、補正を含む線形方程式、
  固定点と座標変換の恒等式を扱う。反復の収束や大域的な最適性は主張しない。

```sh
python3 -B tools/bioc/compare_dmm.py "$cli"
```

## 短いランダムウォーク

- [Walktrap の手引き](../../examples/bioc/walktrap.md)に沿って、
  [Pons と Latapy の距離](https://arxiv.org/abs/physics/0512106)で隣接する群の組を比較した。
  [小さいグラフの全列挙](../../tools/bioc/check_walktrap.py)では、4 頂点の無向単純グラフ
  64 通りと対角を持つ重み付きグラフ 1 通りについて、1、2、4 歩の遷移行列を分数で求めた。
  到達確率、履歴から再構成した所属、各段階のモジュラリティ、合計 483 回の結合で選んだ組の
  平方和の増加と全隣接候補の最小値を照合した。
- [R のグラフ](../../tools/bioc/reference_walktrap.R)は重み付きの 7、11、19 頂点。
  1、2、4、7 歩を [igraph](https://r.igraph.org/reference/cluster_walktrap.html) 2.1.4 と
  [比較した](../../tools/bioc/compare_walktrap.py)。群番号は初出順にそろえた。140 段階中 128 段階で
  分割と得点が一致した。選ばれた分割は 12 通り中 11 通りが一致した。
  19 頂点の 2、4、7 歩で結合順が異なり、7 歩では選ばれた分割も異なる。
  2 歩の 6 回目の例では全候補の最小値が約 0.00144007、R が選んだ組が約 0.00150842。
  3 例とも Yulang は元の行列から計算した最小値と一致し、R の分割についてもその分割での
  モジュラリティを確認した。実装間の完全な一致は前提としない。
- 24 行の座標表 3 組に対し、近傍数 2、4、6 のそれぞれで、無向 KNN、
  順位・Jaccard 係数で重みを付けた SNN の計 9 通りを `bluster` 1.16.0 の
  `clusterRows` と比較した。所属と得点が一致した。
- [回帰テスト](../../crates/yu-core/tests/script_stats/bioc_walktrap.rs)は孤立点、
  重複した出発点、0 歩、実際の自己ループ、重みの拡大、到達不能な群数、子の二重使用も扱う。
  [Lean](../../lean/Yulang/BiocWalktrap.lean) は遷移確率、群平均、結合の増分、
  隣接集合とモジュラリティに関する局所的な恒等式および最小値の条件を扱う。
  優先度付きキューを更新する実装や浮動小数点演算全体の正しさは対象外。

```sh
python3 -B tools/bioc/check_walktrap.py "$cli"
python3 -B tools/bioc/compare_walktrap.py "$cli"
```

## bluster の対応表を再検査する

[索引](../../examples/bioc/bluster.md)の第 1 列を、インストールした `bluster` 1.16.0 の
`getNamespaceExports` と、[配布ソース](https://bioconductor.org/packages/3.24/bioc/src/contrib/bluster_1.24.1.tar.gz)
1.24.1 の `export`、`exportMethods` の和集合に対して別々に照合した。
英字で始まる 36 個、ドットに小文字が続く 3 個が両版で一致した。
このうち 15 種の設定と 16 個の計算で、対応先のモジュールに公開関数の定義があることを確認した。
ほかの 8 個は R のオブジェクト操作として別に示した。S4 のクラス宣言・内部名と演算子は対象外。
1.24.1 に対して確認したのは公開名で、分割・得点の比較は 1.16.0 を使った。

```sh
python3 -B tools/bioc/check_bluster.py
python3 -B tools/bioc/check_bluster.py --source bluster_1.24.1.tar.gz
```

## 型付きの表から求める Gower 距離

[施設の例](../../examples/stats/gower.md)と同じ関数を使い、
`cluster` 2.1.8.2 の [daisy](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/daisy.html)
と既定の選択、重み、非対称な二値、順序、順位、正の値の対数を比較した。
8、12、19、25、32 行の合成表で全 6,366 組を照合した。比較できない 2,078 組は
両方で欠損、残りは絶対許容誤差 2e-12、相対許容誤差 2e-10 で一致した。

別に 2 の 1165 乗を起点とする整数、真偽値、分類の直積を作り、各列に欠損も加えた。
Python の `Fraction` で重みを再計算して、上三角の 630 組、全 1,296 マスの距離と
有効な列数を照合した。`script_stats` では両符号の 1.7e308、欠損に隠れた非数、
極端な重み、空の表、PAM・CLARA・DIANA・平均連結法への受け渡しと中止条件も検査する。

[Lean](../../lean/Yulang/StatisticsGower.lean) の対象はマスクの対称性、比較可能性、
共通の整数目盛りでの重み付き平均の範囲と厳密な代数の恒等式。浮動小数点実装と
R のコードの対応、任意の入力での三角不等式は主張しない。

```sh
python3 -B tools/bioc/compare_gower.py "$cli"
```

## Gap 統計量と群数の選択

[手引き](../../examples/stats/gap.md)の `gap_from_samples` に、R の
[clusGap](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/clusGap.html)
が渡した参照標本 28 個を入力した。`cluster` 2.1.8.2、Ward.D2、距離の 1〜4 乗で
計 6 表の log W、列平均、Gap とシミュレーション誤差を照合した。
各標本の曲線は SciPy の Ward 法の分割と Python で全組を列挙した値を使った。
選択規則は 6 表に各 3 倍率と、同点や閾値上の値を含む別の 52 例で
`maxSE` と比較した。五つの規則で計 350 件が一致した。

乱数列は R と異なる。NumPy の SVD と別実装の乱数更新で 2 種の参照領域から
各 4 標本を作り、9 行 2 列、7 行 9 列、階数 1 の 10 行 4 列で計 24 曲線、
各組の先頭 2 標本、Gap、誤差、最後の乱数状態を比較した。主成分の符号を合わせた。
`script_stats` では両符号の 1.7e308 と最小正数を含む log W、定数列、
比較対象の形状と群数、ゼロ分散での中止も検査する。

[Lean](../../lean/Yulang/StatisticsGap.lean) の二乗距離に関する恒等式は任意の有限リストで、
選択の補題は整数の閾値と平行移動で記述した。参照分布の妥当性、主成分の算出、
最適な群数が得られることの証明は対象外。

```sh
python3 -B tools/bioc/compare_gap.py "$cli"
```

## 対称行列の固有値分解

[実対称行列](../../examples/stats/spectral.md)の固有値を R 4.5.2 の `eigen` と
NumPy の `eigh` に対して照合した。1〜24 次で、零行列、負の固有値、重根、特異な行列、
全体を 10 の ±180 乗で拡縮した行列を含む 15 例。軸の選び方に依存しない量を比較した。
単位行列との差を成分ごとに調べた直交性の最大誤差は 3.6e-15 以下、
全体の拡縮を戻した固有方程式の最大残差は 1.3e-14 以下。
固有値だけの経路の結果、再構成、各固有値の絶対値で組み立てた行列、階数と
特異な系の最小ノルム解も照合した。

最小正数の非対角成分を持つ 2 次の行列では個々の積を丸めると再構成値が 2 倍になった。
極端な固有値があり、項の和が小さいか非有限のときは、二進の整数単位で再計算する。
右辺が極端なときにも、射影の和を固有値で割るまで丸めない。
`script_stats` はこの二つの例と、桁が離れた対角ブロックを扱う。
[Lean](../../lean/Yulang/StatisticsSpectral.lean) では 2 軸間の回転、非対角成分の消去、
トレースと行列式の保存を厳密な演算で扱う。全体の収束や丸め誤差に対する保証は含まない。

```sh
python3 -B tools/bioc/compare_spectral.py "$cli"
```

## 主座標分析

[主座標分析](../../examples/stats/ordination.md)は R 4.5.2 の `cmdscale` 5 例と
`vegan` 2.6-10 の `wcmdscale` 20 例で照合した。ユークリッド、マンハッタン、
最大成分差、Canberra の距離を使い、各表について等重みと不等重み、
補正なしと Lingoes の補正を組み合わせた。固有値、グラム行列、2 種の適合度、
補正定数を比較した。NumPy と SciPy で重み付き中心化行列を明示的に作り、
負の軸のグラム行列、入力距離と補正後距離に対する再現誤差と新しい 60 点の投影も検査した。
`cmdscale(add=TRUE)` が使う Cailliez 法はこの比較に含めない。

[Lean](../../lean/Yulang/StatisticsOrdination.lean) は二重中心化、二乗距離の復元、
補正による行列成分の変化、重み付き座標、投影の平行移動と適合度の関係を扱う。
任意の標本での固有値の符号判定や R と同じ閾値になることは主張しない。

投影では距離が 10¹⁶ と 10¹⁶ − 2 で、学習した 2 点が 2 離れている例を追加した。
元の式では、距離を二乗した後の引き算で座標の絶対値が約 1.35 × 10¹⁶ となった。
最小の二乗距離を引くときに積の前に差を取ることで、期待値 10¹⁶ − 1 に対する
相対誤差は 4 × 10⁻¹⁶ 未満になった。入力した距離の最大値と学習時の最大距離の比が
10¹²⁰ より大きく、距離に差があるときは、二進の整数単位で射影を計算し最後に丸める。
距離 10¹⁵⁵ とそこから 2 ulp 大きい値も検査した。
Lean の補題は二乗距離の平行移動と、分母を払った積和の各項を扱う。

```sh
python3 -B tools/bioc/compare_ordination.py "$cli"
```

## 距離の再現と群数の図

[12 館の配置](../../examples/yumark_statistics/ordination.yu)では、SVG の軸目盛りから
各館のマーカー間の距離を再計算し、元の五つの列から求めた非類似度と合わせて、
全 66 点の Shepard 図の座標と、ずれが大きい上位 4 組の名称・値・符号を調べる。
[土日の利用者数](../../examples/yumark_statistics/gap.yu)では、二つの参照標本の図で
観測した 12 点の位置が平行移動で一致すること、誤差バーの両端と中央の値、
強調する候補の位置を確認する。`tools/stats/check_figures.py` が
同じ呼び出しに対するメソッド版と関数版の描画命令も照合する。

## 代表点による主座標分析

[代表点の選択と投影](../../examples/stats/ordination.md#代表点で軸を決め必要な行だけを投影する)では
上の 5 組の学習点と各 3 点の追加点を混ぜ、元の行番号を指定して学習した。
20 通りについて各代表点と追加点の座標を確認し、4 行の重複を含む部分選択も照合した。
最遠点を順に選ぶ処理は、毎回すべての点と選択済みの点の距離を並べ直す NumPy の計算と、
行番号、最近点、距離、各段階の最大距離を比較した。

[回帰テスト](../../crates/yu-core/tests/script_stats/ordination.rs)では 10 点から 4 点を選ぶのに
9 + 8 + 7 + 6 = 30 回、その 4 点での学習に 6 回、全点の投影に 24 回、
代表点 2 点とそれ以外の点 3 点を含む部分選択に 12 回の距離の読み取りを確認した。
同じ点を複数回指定すればその分だけ読む。10 億点を返す仮想の距離空間でも、
無作為に選んだ 5 点に基づいて 4 点を投影した。全件走査の時間を計測したものではない。
[Lean](../../lean/Yulang/StatisticsClustering.lean) では代表点追加時の最近距離、
最大距離の上界、選択と投影で必要な距離の組数の恒等式を扱う。
近似した座標の精度や選んだ代表点が最適であることの保証は含まない。

## 投影した点どうしの距離

`validate_landmarks` では代表点と行番号の重ならない検査用の点を指定する。
前節の 20 通りで検査用の 3 点から 3 組ずつ取り、入力距離、投影後の距離、差の符号と
絶対値の順位、二乗平均平方根誤差、入力距離に対する相対誤差を NumPy と SciPy で照合した。
[Lean](../../lean/Yulang/StatisticsOrdination.lean) の `validation_stress` は二つの二乗平均平方根の
比で共通の件数が消える関係を扱う。入力距離がすべて 0 の場合は比を定義しない。
[描画の回帰テスト](../../crates/yu-core/tests/script_stats/bioc_cluster_graphics.rs)で、
この場合も 3 種類の図が作れ、検査後に距離を追加で読む必要がないことを確認した。

[展示室](../../examples/yumark_statistics/landmarks.yu)の例では、床の六つの目印と
検査用の 5 点を描いた図の目盛りと座標から 55 組の平面距離を読み戻した。
下段の比較図は検査用の点だけの全 10 組で、二乗平均平方根誤差は約 2.1084 m。
天井にも独立の目印を足し、軸数を 3 に変えた例では、同じ 10 組で 10⁻⁶ m 未満となった。
この例は座標から直接計算した距離を使っており、観測誤差のある測量の精度を表すものではない。

## 最終版の検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --offline --workspace` が通った。
  `script_stats` は追加した 98 件を含む 606 件すべてが通った。ほかのテストバイナリの全件実行、
  任意のホスト機能を有効にした外部ファイル入出力、Pages 公開はこの検査に含まない。
- [Bioc のガイド](../../tools/bioc/check_guide.py)は 120 件、うちローカルファイルを使うものは 12 件。
  [同メソッドの検査](../../tools/bioc/check_methods.py)は 792 件、異なる名前は 597 個。
  [統計ガイド](../../tools/stats/check_guide.py)では 1,314 個の公開値をまとめて取り込む場合と
  個別に別名を付ける場合、165 例の実行を調べた。
  [統計の既定メソッド](../../tools/stats/check_methods.py)は `std::stats::methods` の
  843 名について関数などと照合した。各構造体の固有メソッドまではこの数に含めない。
- [作図](../../tools/stats/check_figures.py)は 67 メソッドの寸法と描画命令を関数呼び出しと照合。
  YuMark 13 原稿の PDF 17 ページと HTML 中の SVG 40 点を検査した。
  今回の 6 原稿から生成した PNG 7 枚はリリース版の再生成とバイト単位で一致した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  [Lean CI](../../.github/workflows/lean.yml)の実行例 24 本が通った。
  [公理監査](../../lean/Audit.lean)に加えた 95 件を個別に確認し、依存する公理は
  `propext`、`Classical.choice`、`Quot.sound` の範囲だった。補題ごとの仮定と
  結論の範囲は各節に記した。スクリプトの推論・実行と Lean の核の対応全体は未証明。

実行時はネイティブ版と Wasm 版でビルド先を分け、比較器の入力は検査ごとに別のディレクトリに書いた。
次はルートから実行する手順で、`out` はこの検査に使う空のディレクトリを指す。

```sh
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/native" YULANG_CACHE=off
cargo build -p yu-core --locked --offline --release --features syntax,pdf --lib --bin yulang --example math_pdf
cargo test --locked --release --offline -p yu-core --features syntax,pdf --test script_stats -- --test-threads=2
cli="$CARGO_TARGET_DIR/release/yulang"
python3 -B tools/bioc/check_guide.py "$cli" --write-yu "$out/bioc-guide"
python3 -B tools/bioc/check_methods.py "$cli" --write-yu "$out/bioc-methods"
python3 -B tools/stats/check_guide.py "$cli" --write-yu "$out/stats-guide"
python3 -B tools/stats/check_methods.py "$cli" --write-yu "$out/stats-methods"
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$CARGO_TARGET_DIR/release/examples/math_pdf"
```

Wasm の生成には `wasm-bindgen` 0.2.130 を使った。[照合器](../../tools/stats/compare-wasm.mjs)は
同じソースを CLI、Playground の `run`、`rerun` に渡し、エラーがなく標準出力が同じかを調べる。
以下は上の 4 組の入力を使う例である。各節の数値比較の入力も `--write-yu` で保存して同じ方法で比較した。

```sh
export CARGO_TARGET_DIR="$out/wasm"
cargo rustc --locked --offline -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
  -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/pkg" \
  "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/yu_playground.wasm"
echo '{"type":"module"}' > "$out/pkg/package.json"
for group in bioc-guide bioc-methods stats-guide stats-methods
do
  node --max-old-space-size=2650 tools/stats/compare-wasm.mjs "$cli" "$out/pkg" "$out/$group/"*.yu
done
```

最終版では、保存した入力 703 本すべてで 3 回の標準出力が一致した。
統計ガイドの実行中に親シェルが終了したため、進行中の 167 本の照合はそのまま最後まで追い、
後続のメソッド 70 本を別に実行した。保存したファイルの一覧と各照合の成功記録を
パスで突き合わせ、未実行と二重集計がないことを確認した。

| 入力 | 本数 |
| --- | ---: |
| Bioc のガイドとメソッド | 108 + 64 |
| 統計のガイド・一括取り込み・別名での取り込みとメソッド | 167 + 70 |
| グラフと診断、連結成分と併合の全列挙、統計側の距離・階層・分割指標 | 10 + 1 + 18 |
| 行列、集計、グラフ、近傍、疎行列、読み出しと要約の比較器 | 139 |
| 複数の分割、階層、ミニバッチ、アフィニティ伝播、自己組織化マップ、混合モデル、Walktrap、Gower、Gap、固有値、主座標の比較器と全列挙 | 108 |
| 再標本化、PAM と CLARA の比較・全列挙・例 | 9 |
| 極端な値、仮想の距離空間、代表点、検査用の点と作図を抜き出した追加の入力 | 9 |

このうち最後の 9 本は検査時の一時入力である。二つの代表点の距離を s、
新しい点までの距離を順に x、y とすると、二点の中点から最初の代表点に向かう座標は
(y² − x²)/(2s) で求まる。s が 10⁻¹⁵⁴、1、10¹⁵⁴ の計 10 例で、入力の浮動小数点数を
Python の `fractions.Fraction` に直し、最後にだけ丸めた数と照合した。
非零成分の最大相対誤差は 3.0 × 10⁻¹⁶ 以下、期待値 0 の成分はすべて 0 だった。
恒久的な回帰例は[主座標](../../crates/yu-core/tests/script_stats/ordination.rs)、
[添字による距離](../../crates/yu-core/tests/script_stats/clustering.rs)と
[作図](../../crates/yu-core/tests/script_stats/bioc_cluster_graphics.rs)にある。
