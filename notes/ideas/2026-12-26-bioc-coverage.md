# Bioconductor と Yulang で共通に扱える計算

2026-12-26 のメモ。比較の基点は `0286b8c897`。
[使い方](../../examples/bioc/README.md)と[行列の向き](2026-12-23-bioc-pca-orientation.md)も参照。
四つの課題について、実装後の件数と照合した範囲を[検査記録](../verification/2026-12-26-bioc-matrix-pca.md)にまとめた。

## 何を数えたか

[Bioconductor 3.24](https://bioconductor.org/news/bioc_3_24_release/) には
ソフトウェアだけで 2,521 パッケージがある。Yulang の一つの操作が R では複数の
パッケージにまたがることがあり、同じ名前でも入力や返り値が違う。全体を単一の移植率では表さない。

| 比較対象 | 基点での観察 |
| --- | --- |
| `std::bioc` と配下 | 公開関数 556、構造体 40、role 26。実行例はサブディレクトリを含めて 28 本 |
| PCA の作図を含む範囲 | [ガイドの検査](../../tools/bioc/check_guide.py)で 31 モジュール、公開関数 571、型と role 67。[メソッド](../../tools/bioc/check_methods.py)は受け手ごとに 608 件、名前 433 個 |
| [MatrixGenerics](https://bioconductor.org/packages/release/bioc/html/MatrixGenerics.html) 1.22.0 と 1.26.0 | `row` と `col` から始まる 76 名を [72 メソッド](../../examples/bioc/matrix-generics.md)に対応付けた。平均と合計には別名がある |
| [PCAtools](https://bioconductor.org/packages/release/bioc/manuals/PCAtools/man/PCAtools.pdf) 2.22.4 と 2.26.0 | 2.22.4 の 13 名が [対応表](../../examples/bioc/pcatools.md)にある。2.26.0 の公開名は 15 個。追加分は関数 `geom_encircle` と描画用オブジェクト `GeomEncircle` |

旧版と新版は配布ソースの `NAMESPACE` を比較した。公開名の照合、同じ例に対する数値の照合、
R の引数やオブジェクトをそのまま扱えるかという三つの問いを区別する。

## 基点で挙げた四つの課題

- **疎行列と遅延行列**。圧縮列から行ごとの和や行列ベクトル積を求めるたびに転置を作っている。
  連続ブロックを読むときは、同じ軸の添字を何度も検査している。和の順序、桁落ちの補正、
  有限値の検査、読み出す領域を保って中間データを減らす。コピー量と処理時間を比較する。
- **注釈と測定行列**。別表の注釈を ID で結合し、ID を指定した部分選択で測定と付随する座標の
  対応を保つ。列の指定は位置、文字列は ID や値として使う。注釈だけの操作で遅延行列を読まない。
- **PCAtools の囲み線**。既存の `encircle` は固定 24 方向の支持線で作る多角形。
  点群の凸包をなめらかに描く選択肢を加える。点が一つの群、一直線上の群、同じ点の反復を含める。
- **可視化**。主成分得点の群の違いと、どの測定項目がどの軸に寄与したかを同じ分析結果から読めるようにする。
  公開する図は実行例から生成し、数値と表示を別々に検査する。

## 実装を試す入口

最初の二つは各手引きの冒頭で用意する `m`、`x`、`zones` を使う。
後の二つは[部屋の響きの例](../../examples/yumark_statistics/pcatools_profile.yu)で求めた `fit` を使う。
注釈の列位置は 0 から数え、0 が測定 ID、1 が部屋、2 が時間帯に当たる。

| 目的 | 例 | 手引き |
| --- | --- | --- |
| 必要な範囲だけ読む | `m.matrix_region 40000 1 2 2` | [行列の一部分を読む](../../examples/bioc/sources.md)、[計測](../verification/2026-12-26-bioc-scans.md) |
| 地点の区分を別表から追加して、ID の順に取り出す | `(x.annotate_samples zones).select_sample_ids ["3","01"]` | [注釈と反復観測](../../examples/bioc/annotations.md) |
| 部屋で色と囲み線、時間帯で記号を決める | `fit.biplot_layer (geom_encircle {}) 1 (just 2) 0 1 0` | [曲線で群を囲む](../../examples/bioc/pcatools.md#曲線で群を囲む) |
| 上位 5 項目を三つの軸で比較する | `fit.loading_profile [0,1,2] 5` | [数値の読み方](../../examples/bioc/pcatools.md#同じ項目を複数の軸で比べる)、[作図例](../../examples/yumark_statistics/pcatools_profile.yu) |

## 群を見つけ、測定表に戻す（2026-12-27 追記）

1. [近傍グラフ](../../examples/bioc/neighbors.md)から連結成分と Louvain 法の分割を求める。
2. [群の境目と分割の比較](../../examples/bioc/clusters.md)で、近い別の群と
   近傍で優勢な群を調べる。解像度を変えたときに、もとの群がどう移るかを[帯で示す](../../examples/yumark_statistics/README.md#通行量から地点を分ける)。
3. 地点 ID で群を測定表に書き戻し、[群ごとに測定行列を集計する](../../examples/bioc/annotations.md#注釈の値で測定をまとめる)。
   列位置がそろった疎行列は、圧縮列のまま群別の合計と平均を求められる。
4. [分割の安定性](../../examples/bioc/stability.md)を、条件を変えた場合と観測を復元抽出した場合で調べる。
   群の組を比較できなかった回を区別し、各組に使えた回数を確認する。
5. [PAM と CLARA](../../examples/stats/medoids.md) で各群の代表点を実際の観測から選ぶ。
   全行で選ぶ場合と、小さな標本から選んで全行で評価する場合を比べる。
6. [複数の分割を組み合わせる](../../examples/bioc/ensemble.md)。群どうしの対応をグラフにし、
   分割ごとの 1 票を各観測に戻す。初めの群を保ったまま重心だけを分け直す方法も選べる。
7. 地点と時刻の両方を[樹形図とヒートマップ](../../examples/bioc/heatmaps.md)で並べる。
   すでにある木を使えば、遅延行列を読まずに順番を決め、あとで必要な範囲を選べる。
8. 大きな表は[ミニバッチ k-means](../../examples/bioc/minibatch.md)でブロックごとに中心を更新する。
   乱数の状態と各中心の累積件数を使って続きから学習できる。
9. 各群の代表点を[アフィニティ伝播](../../examples/bioc/affinity.md)で探す。
   類似度行列を保って選好度を変え、収束の有無、代表と各群の大きさを調べる。
10. [自己組織化マップ](../../examples/bioc/som.md)で近い測定値を格子の上に並べる。
    [朝と夕方の図](../../examples/yumark_statistics/README.md#自転車が集まるのは朝か夕方か)では、
    観測数、隣接区画の違い、各測定項目の値を同じ配置で比較する。
11. [合計の違う件数表](../../examples/bioc/dmm.md)から群の平均構成とばらつきを学習する。
    新しい行について、すべての群の所属確率を比較し、近い群が複数ある場合を見分ける。
12. [Walktrap](../../examples/bioc/walktrap.md)で近傍グラフの数歩先の到達確率を調べる。
    隣接する群を結合した履歴から群数を指定したり、解像度を変えて分割を選び直したりする。
13. 数値、カテゴリ、真偽値の混じる表から [Gower 距離](../../examples/stats/gower.md)を求める。
    欠損や重みの影響を行の組ごとに調べ、同じ表を使って代表点と階層を比較する。
14. [Gap 統計量](../../examples/stats/gap.md)で数値表を分ける群数を選ぶ。
    元の座標か主成分の方向で参照標本を作り、五つの選択規則を同じ曲線で比較する。
15. 距離の表から[主座標分析](../../examples/stats/ordination.md)で点を並べる。
    [固有値の符号](../../examples/stats/spectral.md)、距離の再現誤差と補正の影響を比べ、
    軸を固定して後から観測を投影する。
16. [代表点だけで軸を学習する](../../examples/stats/ordination.md#代表点で軸を決め必要な行だけを投影する)。
    全点を走査できるときは最寄りの代表点までの距離を基準に次の点を選ぶ。
    位置を指定すれば、学習したあとで離れた数行だけを同じ軸に投影できる。
17. [行番号から距離を計算する](../../examples/stats/clustering.md#自作の距離を渡す)関数を渡し、
    代表点と異なる組で誤差を検査する。[展示室の例](../../examples/yumark_statistics/README.md#床の点だけで高さは分かるか)では
    高さの違う目印を追加してから同じ点どうしの距離を比較した。

[bluster の対応表](../../examples/bioc/bluster.md)に 15 種の分割設定と 16 個の計算、
R のオブジェクト操作 8 個を記載した。bluster や igraph の照合対象、ラベルや半径の扱いの違いは
[群の分割と比較の検査](../verification/2026-12-27-bioc-clusters.md)に記録した。
[最終版の範囲](../verification/2026-12-27-bioc-clusters.md#最終版の範囲)には、
Bioc、作図、汎用統計を分けて実装数と検査の範囲を示した。

## 境界

注釈付きの数値行列、遅延・疎行列、欠損、主成分、近傍、整数区間には共通の処理がある。
R の S4 の継承、パッケージ固有の解析手順、注釈データベースの配布までは含まない。
[FASTQ と SRA](../../examples/bioc/fastq.md) や [接触表](../../examples/bioc/pairs.md)も、
読み書きできる形式と、そこから何を推定するかを分けて考える。
