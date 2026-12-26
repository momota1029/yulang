# 統計図を YuMark の原稿に置く

[自動車の停止距離](main.yu)では速度と距離を 50 件ずつ与え、回帰直線と信頼帯、
当てはめ値に対する残差、残差の正規 Q–Q 図を同じ紙面に置く。
[植物の乾燥重量](groups.yu)では 3 群の箱ひげ図と平均を描き、
[テューキー法](../stats/comparisons.md)で求めた全 3 組の平均差と同時信頼区間を比較する。
[水位の予測](series.yu)では 98 年分の観測から推定したモデルで 12 年先までの予測区間を描く。
[観測地点の主成分分析](pcatools.yu)は架空の 8 地点で測った 7 項目から、
寄与率、得点と負荷量、主成分の組ごとの散布図、注釈との相関を 2 ページにまとめる。
[地点と時間帯の比較](pcatools_groups.yu)では点の色と形に異なる注釈を割り当てる。
[通行量から地点を分ける](pcatools_clusters.yu)では、主成分得点が近い地点を結んで群を求める。
[時間帯ごとの増減](clustered_matrix.yu)では、地点と時刻の両方を並べ替え、樹形図とヒートマップを描く。
[自転車の貸し出しと返却](som.yu)では、増減が似た地点を六角格子の上に置き、朝と夕方を比べる。
[図書館の距離](ordination.yu)では、施設の違いが図にどれだけ残るかを調べる。
[展示室の高さ](landmarks.yu)では、代表点だけで決めた軸にほかの点を投影し、距離を確かめる。
[週末の利用者数](gap.yu)では、二通りの比較用の標本で選ぶ群数が変わる様子を描く。
[川向こうの店](neighborhoods.yu)では、道のりと直線距離でどの店が駅から近いかを比べる。
[丸めた紙](isomap.yu)では、近くの点をたどる距離から元の並びを再現する。
[駅の混み方](embeddings.yu)では、t-SNE と UMAP の図で近所に残った駅を数える。
[二つの輪](procrustes.yu)では、t-SNE の初期位置を変えたときにどの点が動くかを調べる。
[新しい地点の射影](pcatools_files.yu)では CSV で学習し、列数も行の順番も違う TSV の地点を加える。

<img src="stopping.png" width="540" alt="停止距離の回帰結果。速度とともに停止距離が伸び、残差の正規 Q–Q 図では右端の 2 点が基準線の上方に離れている。">

はじめの 3 本の原稿には R の公開データ [cars](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/cars.html)、
[PlantGrowth](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/PlantGrowth.html)、
[LakeHuron](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/LakeHuron.html)
の観測値を収録した。図は実行時に Yulang の関数で描く。R のインストールや画像ファイルは不要。

## 日照時間を選んで本文と図を一緒に変える

[どちらの株が重い？](sunlight/main.yu)では、肥料 A と B で育てた架空の 8 株を比べる。
全体では A が平均で 0.5 g 重い。日照 1 時間以上に絞ると両群の平均は等しくなり、2 時間以上では B が 0.5 g 重くなる。
4 時間以上の株はない。灰色の棒は日照条件に合わず集計に含めなかった株、右端の「該当なし」は平均を計算できなかったことを示す。

[日本語の紙面](https://yulang.momota.pw/sunlight/ja/)と[英語の紙面](https://yulang.momota.pw/sunlight/)で
日照時間の下限を選べる。[英語の原稿](sunlight/main_en.yu)も同じ[集計](sunlight/plants.yu)と[作図](sunlight/chart.yu)を使う。

[標準書体](../yumark_graphics/README.md)を用意し、リポジトリのルートで実行する。

```sh
cargo build --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yulang --bin yumark-app --example math_pdf
out=${CARGO_TARGET_DIR:-target}/debug
src=examples/yumark_statistics/sunlight/main.yu
"$out/yulang" test "$src"
"$out/yulang" paper --strip-source "$src" "$out/sunlight.html" \
    "0 時間以上" "1 時間以上" "2 時間以上" "3 時間以上" "4 時間以上"
"$out/yulang" -o "$out/sunlight.pdf" "$src"
```

英語版では `src` を `examples/yumark_statistics/sunlight/main_en.yu` に、
選択肢を `"0 h" "1 h" "2 h" "3 h" "4 h"` に替える。
README から開く見本の更新時は、英語版を [web/sunlight/](../../web/sunlight/)、
日本語版をその下の `ja/` に、それぞれ `index.html` と `paper.pdf` の名前で置く。
HTML の `title` は原稿の表題に合わせ、英語版では `lang="en"` と選択欄の
`aria-label="Minimum hours of sunlight"` を指定する。
README の比較画像は日照 0 時間以上と 2 時間以上を選んだときのボタン、集計文、図を写したもの。

[ボタン付きの HTML](../../apps/yumark-app/web/README.md) は五つの条件をあらかじめ組版しておく。
PDF では、作業ディレクトリに `yumark-choice.txt` がなければ 8 株すべてを使う。
固定の条件を原稿に並べるには、末尾の `\compare(hours)` を次の二段落に置き換える。

```yulang
\compare(0)

\compare(2)
```

`\my compare cutoff:` の下に、説明の段落と図を字下げして書いた。
途中の空行は段落を分ける。字下げを戻した `\compare(hours)` がこの文書を描く。
`\my d = compare 2;` と置いた時点では集計を行わず、単独の段落に `\d` と書くたびに集計する。

本文と図の間に説明を挟みたいときは、
次のように集計結果を原稿内で束縛する。どちらの書き換えも、上記の PDF コマンドで組版する。

```yulang
\my data = sample 2;
日照 2 時間以上。\summary(data)。

\weights(plants, data)
```

[集計とテスト](sunlight/plants.yu)では、同じ日照時間の 2 株を一組として選び、全体の株数と肥料別の平均を求める。
[図](sunlight/chart.yu)はどの組を選んだかと、計算済みの平均を受け取る。図の目盛りと間隔は、この 4 組の値に合わせてある。
`yulang test` は下限ごとに 1 件、合計 5 件で、選んだ組と集計結果を検査する。図の配置やボタンの操作は検査に含めない。

## 実行する

[描画の例](../yumark_graphics/README.md)と同じ標準書体を使う。
リポジトリのルートで次を実行する。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
out=${CARGO_TARGET_DIR:-target}
for file in main groups series pcatools pcatools_groups pcatools_profile pcatools_clusters \
  clustered_matrix som ordination landmarks gap neighborhoods isomap embeddings procrustes pcatools_files; do
  src="examples/yumark_statistics/$file.yu"
  "$out/release/yulang" -o "$out/$file.pdf" "$src"
  "$out/release/examples/math_pdf" --html "$src" "$out/$file.html"
done
```

原稿の前半で `use std::mark::stats::*` を開く。
例えば `my trend = speed.regression_plot 0.95 distance` は
`my trend = regression_plot 0.95 speed distance` と同じ図を作る。
本文の `\figure:speedline[速度と停止距離]{\trend;}` が図と説明を配置する。
[群の比較](groups.yu)のように、本文の図の位置で直接
`\bar_plot(labels, groups.map mean)` と呼ぶこともできる。
すべての作図関数は `std::mark::drawing` の `picture` を返す。
このモジュールの `StatisticalGraphics` がメソッドを提供する。
[数値だけを使う場合](../stats/plot_data.md)は描画モジュールを読み込まなくてよい。

## PCA の図を描く

<img src="pcatools-1.png" width="410" alt="主成分分析の第1ページ。最初の2成分で寄与率は約80%。横軸の第1主成分で地点のグループAとBが分かれた。">
<img src="pcatools-2.png" width="410" alt="第2ページ。最初の3成分の散布図行列と、観測時刻・温度・深さ・速度との相関。補正後も印が残るのは第1主成分と観測時刻・温度、第2主成分と深さ。">

[主成分分析](../bioc/pcatools.md)の作図では `use std::mark::pcatools::*` を開く。
`PcaGraphics` の `fit.screeplot`、`fit.biplot_by 1 0 1 3`、`fit.plot_loadings 0 5` が
第 1 ページの 3 図。`fit.pairsplot [0,1,2]` と `fit.eigencorplot [0,1,2] [2,3,4,5]` が第 2 ページに続く。
[原稿](pcatools.yu)では 4 つの数の意味が見えるように、局所関数を使って
`score_plot(group=1, x=0, y=1, top=3, fit)` と書いている。
色分けのほかに囲みを描くときは `fit.biplot_encircled 1 0 1 3`、色分けが不要なら `fit.biplot 0 1 3` を使う。
見本は `pdftoppm -scale-to 1360 -png "$out/pcatools.pdf" examples/yumark_statistics/pcatools` で作成できる。

## 地点と時間帯を同時に読む

[原稿](pcatools_groups.yu)では `fit.components_for_variance 80.0` で得た個数を
`fit.screeplot_marked` に渡す。`fit.biplot_shaped 1 2 0 1 0` と
`fit.pairsplot_shaped 1 2 [0,1,2]` では地点の色と時間帯の形が共通になる。
対角の棒は各区間の観測数を地点別に積み上げたもの。

<img src="pcatools_groups-1.png" width="410" alt="第1、第2主成分で分散の81.6%を説明する。岸壁、公園、丘を色分けし、朝、昼、夕方は点の形で区別した。">
<img src="pcatools_groups-2.png" width="410" alt="散布図行列の対角には地点ごとの観測数。最初の3成分と距離、時刻、風速との相関が順に強い。">

## 部屋の響きを三つの主成分で比べる

[原稿](pcatools_profile.yu)では、18 回の測定と部屋・時間帯の[注釈](../bioc/annotations.md)を
ID で合わせてから主成分を求める。`fit.biplot_layer` に `geom_encircle` で作った設定を渡し、
同じ部屋の記録を曲線で囲む。横軸を保ったまま縦軸を第 3 主成分に替えて重なりを見る。
`fit.loading_map` と `fit.contribution_plot` は同じ 5 項目を選ぶ。
[数値の見方](../bioc/pcatools.md#同じ項目を複数の軸で比べる)も参照。

<img src="pcatools_profile-1.png" width="410" alt="第 1、第 2 主成分で重なっていたスタジオの午後とホールの午前が、第 3 主成分で上下に分かれる。">
<img src="pcatools_profile-2.png" width="410" alt="上位 5 項目の符号付き負荷量と二乗の内訳。ピーク音量と低音が第 3 主成分の二乗和の約 55% を占める。">

## 通行量から地点を分ける

[原稿](pcatools_clusters.yu)では、架空の 18 地点で測った朝・昼・夕の通行人数から主成分得点を求め、
各地点を近い 3 地点と結ぶ。[近傍グラフの分割](../bioc/clusters.md)で使う解像度だけを変え、
同じ位置の点を見比べる。ラベルを付けた 3 点のうち、A06 と A07 は初めは別の群に属し、
解像度を上げるとこの 2 点だけで一つの群になる。

`std::mark::clusters` の `cluster_map_at` は指定した点にだけ ID を添える。
`named_separation_plot` では、近似シルエット幅と近傍純度を同じ行で比べられる。
`cluster_flow` は両側の群に共通する地点数を帯の太さで表す。

<img src="pcatools_clusters-1.png" width="410" alt="主成分得点が近い地点を結ぶと 6 地点ずつの 3 群に分かれる。A06 は近似シルエット幅が最も小さく、近傍純度は 0.75。">
<img src="pcatools_clusters-2.png" width="410" alt="解像度を 1.8 にすると 4 群に分かれる。左の群 0 と群 1 から細い帯が 1 本ずつ右の群 1 に入る。">

## 人通りが増えたのは何時か

[原稿](clustered_matrix.yu)では、9 地点で 6 時間帯の人数を普段と比べた。
各地点は `diana`、各時間帯は `hclust_average` でまとめた。
`cut_dendrogram` で群番号を添え、同じ木を `order_by_trees` に渡す。
[ヒートマップ](../bioc/heatmaps.md)の `heatmap_values_at 8.0` は、
色の両端を固定したまま 8 人と 9 人の違いを数字で示す。

<img src="clustered_matrix.png" width="540" alt="樹形図で上から 3 地点ずつに分かれる。ヒートマップでは群 0 は朝、群 1 は昼、群 2 は夕方から夜の時間帯が濃い青緑になる。">

## 自転車が集まるのは朝か夕方か

[原稿](som.yu)では、架空の 30 地点で返却数から貸し出し数を引いた値を、朝と夕方に分けて使う。
[自己組織化マップ](../bioc/som.md)を学習し、`som_overview` で各区画の地点数と隣接区画までの
距離の合計を、`som_components_at` で朝夕の増減を並べる。隣が多い中央の区画では距離の合計が
大きくなりやすい。観測数が 0 の区画にも学習したコードがある。

<img src="som.png" width="540" alt="12 区画の六角格子。区画 0 では朝に自転車が減り、夕方に戻ってくる。区画 11 はその逆で、区画 10 の地点数は 0。">

## 図で近い二館は本当に似ているか

[原稿](ordination.yu)では、座席数や開館日など五つの項目から
[Gower 距離](../stats/gower.md)を計算し、PAM で代表館を三つ選ぶ。
[主座標分析](../stats/ordination.md)で 2 軸に配置した 12 館のうち、
G 館と H 館は図の上では近いが、立地も週末の開館日も違う。
下の図では、元の距離の再現誤差が最も大きいこの組を橙で示す。

<img src="ordination.png" width="540" alt="図書館を三つの群に分けた主座標図と全66組の距離の比較。G館とH館の元の距離は0.471で、表示座標の距離は0.0814。">

## 床の点だけで高さは分かるか

[原稿](landmarks.yu)では、床の目印六つで[軸を作り](../stats/ordination.md)、別の五点を投影した。
目印は丸、検査用の点は四角で描く。`landmark_shepard` で五点の全 10 組を比べると、
高さが違う A と B の距離が最も大きく変わった。
天井にも目印を追加して三軸で投影し直し、同じ五点の距離の誤差を検査する。

<img src="landmarks.png" width="540" alt="床の六つの目印に検査用の五点を重ねた図。天井の B を含む四組で特に誤差が大きく、A と B は直線距離が 6.08 m、図の距離は 1 m。">

## 比べる相手で群数はどう変わるか

[原稿](gap.yu)では、12 館の土曜と日曜の利用者数を Ward 法で分けた。
[Gap 統計量](../stats/gap.md)の参照標本を元の軸と主成分の方向で作る。
どちらも 1〜6 群の値に上下 1 誤差分を添え、最初の山を基準に選んだ群数を橙で示す。

<img src="gap.png" width="540" alt="元の2列の範囲を使うと参照点は四角形全体に散らばり、2群を選ぶ。主成分方向では参照点が対角線付近に集まり、1群を選ぶ。">

## 地図で近い点は元の表でも近いか

[店までの距離](neighborhoods.yu)では、川の両岸にある 13 店のうち駅から近い 4 店を調べる。
[地図と順位の図](../bioc/maps.md)に同じ店名を置き、入れ替わった相手を一つずつ確かめる。

<img src="neighborhoods.png" width="540" alt="駅から歩いて近い A、B、C、D の 4 店。直線距離では C と D が外れて川向こうの G と H が入る。">

[丸めた紙の原稿](isomap.yu)では、4 列に並んだ 48 点を円筒に巻き付け、
立体座標から [Isomap](../bioc/isomap.md) で 2 軸を求める。
列をたどる線は、元の順序に戻せたかを確かめるために後から引く。

<img src="isomap.png" width="540" alt="手前から見ると折り返していた 4 列が Isomap で伸びる。元の近い 4 点との一致率は約 49% から約 82% に上がる。">

[駅の混み方の原稿](embeddings.yu)では、同じ 24 駅の記録から [t-SNE](../bioc/tsne.md)
と [UMAP](../bioc/umap.md) で地図を作る。
近い順に何駅まで含めるかを変えながら、元の 6 項目から求めた近傍と比べる。
4 駅で区切るときは、[同じ距離の候補を入れ替えたときの幅](../bioc/manifold.md#同じ距離の候補を入れ替えたら何点が残るか)も求める。

<img src="embeddings.png" width="540" alt="朝、昼、夕方に混む 3 群が両方の図で見える。最寄りの 1 駅が一致したのは t-SNE で 20 駅、UMAP で 11 駅。">

[二つの輪の原稿](procrustes.yu)では、共通の近傍表を使い、
乱数の種を変えて Barnes–Hut 法による t-SNE を二度実行する。
[プロクラステス分析](../bioc/procrustes.md)で回転・反転・平行移動と縮尺の違いを除き、
30 回更新したときのずれを図で読み、さらに 85 回続けたときと比べる。

<img src="procrustes.png" width="540" alt="輪を構成する 18 点の近い 2 点はどちらでも同じ。二つの輪を重ねると、L のずれが約 0.69 で最も大きい。">

## 別のファイルの地点を同じ軸に置く

[原稿](pcatools_files.yu)は [4 地点の CSV](../bioc/files/channels.csv) を読み、
一定の基準値を除いた 4 項目で 3 成分を求める。[2 地点の TSV](../bioc/files/held_out.tsv) では
項目の順番を変え、学習に使わなかった行も含めた。`fit.project_feature_file` が
[ID で対応付け](../bioc/files.md#特徴量が行のファイル)、同じ中心と負荷量で得点を計算する。

<img src="pcatools_files.png" width="540" alt="第1成分を横軸に、縦軸を第2成分から第3成分に替えると、重なっていた東と西の得点が−2と2に分かれる。新しい地点では平野が−2、海岸が1。">

図では学習時の 4 地点を丸、予測先の 2 地点を四角で区別した。
縦軸の選択だけを変えて比較できるように、描画範囲と縮尺はどちらも共通にした。
この原稿の範囲とラベルの配置は同梱データ用。別の表を試す場合は
`plot_area` の上下限、点のラベル位置、原稿中の解釈を見直す。
見本は `pdftoppm -singlefile -scale-to 1360 -png "$out/pcatools_files.pdf" examples/yumark_statistics/pcatools_files` で作成できる。

## 図を選ぶ

| 関数 | 描くもの |
| --- | --- |
| `scatter_plot x y` | 対応する行の散布図 |
| `regression_plot level x y` | 最小二乗直線と平均応答の点ごとの信頼帯 |
| `residual_plot fit` | `FittedValues` の当てはめ値と残差。`lm` の結果には `as_fitted fit y` を使う |
| `histogram_plot edges xs` | 棒の面積が相対度数となるヒストグラム。全点を含む境界が必要 |
| `distribution_plot xs` | `histogram_breaks` で階級を選んだヒストグラム |
| `density_plot h xs`、`histogram_density_plot edges h xs` | 標準偏差 h のガウス核による密度曲線。後者は同じ尺度で棒に重ねる |
| `ecdf_plot xs` | 同値をまとめた経験分布。点は跳びの後の値 |
| `qq_chart law xs`、`normal_qq_plot xs` | Q–Q 図と四分位点を通る直線。後者は標準正規分布を使う |
| `qq_band_plot level law xs` | 既知の連続分布の下での各順序統計量の等裾区間と等値線 |
| `pp_chart law xs` | P–P 図と等値線 |
| `survival_plot times events` | Kaplan–Meier 曲線。`true` がイベント、橙色の縦線が打ち切りのあった時点 |
| `roc_plot truth scores` | 偽陽性率と真陽性率。同じスコアはまとめてしきい値を越える |
| `precision_recall_plot truth scores` | 横軸は再現率、縦軸は適合率。階段状の線の下の面積が `average_precision` |
| `time_plot xs` | 1 始まりの観測番号に対する時系列 |
| `forecast_plot xs interval` | 観測値と予測。`estimate`、`lower`、`upper` を持つ区間を渡す |
| `acf_plot lag xs`、`pacf_plot lag xs` | ラグ 0 からの自己相関・偏自己相関。破線は白色雑音を仮定した ±1.96/√n の目安 |
| `trace_plot chains` | 1 行 1 連鎖の推移。色は入力順に 4 色を繰り返す |
| `box_plot labels groups` | 1 行 1 群の箱ひげ図。四分位範囲の 1.5 倍を用いて外れ値を分ける |
| `interval_plot null labels values lower upper` | 指定した参照値、点推定と区間 |
| `coefficient_plot labels table` | 参照値を 0 とした係数表。`lm_table`、`.credible` などの結果を使う |
| `bar_plot labels values` | 符号を区別し、原点をそろえた横棒グラフ |
| `correlation_plot labels rows` | 列間の Pearson 相関。正負で色相を変え、係数を重ねる |

図の幅は本文の 38 字分。比較図の高さは群数、相関行列の高さは列数で変わる。
群や列が多い場合は紙面に合わせて分ける。単位や区間の水準は図の説明に書く。
データ点の自動間引きは行わない。重なった点から度数を判断する場合には
ヒストグラムや経験分布も併用する。

```sh
python3 -B tools/stats/check_figures.py "$out/release/yulang" --math-pdf "$out/release/examples/math_pdf"
```

この検査は関数とメソッドで図の寸法と描画命令が一致することを調べる。
`--math-pdf` を付けたときはさらに pypdf を使って紙面を調べ、HTML 内の SVG も検査する。
停止距離、時間帯ごとの増減と自転車の見本は各 1 ページ、部屋の響きと通行量の見本は各 2 ページを出力する。
複数ページの場合はファイル名の末尾に `-1`、`-2` が付く。

```sh
pdftoppm -singlefile -scale-to 930 -png "$out/main.pdf" examples/yumark_statistics/stopping
pdftoppm -scale-to 1360 -png "$out/pcatools_profile.pdf" examples/yumark_statistics/pcatools_profile
pdftoppm -scale-to 1360 -png "$out/pcatools_clusters.pdf" examples/yumark_statistics/pcatools_clusters
pdftoppm -singlefile -scale-to 1360 -png "$out/clustered_matrix.pdf" examples/yumark_statistics/clustered_matrix
pdftoppm -singlefile -scale-to 1360 -png "$out/som.pdf" examples/yumark_statistics/som
pdftoppm -singlefile -scale-to 1360 -png "$out/ordination.pdf" examples/yumark_statistics/ordination
pdftoppm -singlefile -scale-to 1360 -png "$out/landmarks.pdf" examples/yumark_statistics/landmarks
pdftoppm -singlefile -scale-to 1360 -png "$out/gap.pdf" examples/yumark_statistics/gap
for file in neighborhoods isomap embeddings procrustes; do
    pdftoppm -singlefile -scale-to 1360 -png "$out/$file.pdf" "examples/yumark_statistics/$file"
done
```
