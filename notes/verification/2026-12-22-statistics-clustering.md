# 距離・クラスタ・分割の評価（2026-12-22）

[ガイドと例](../../examples/stats/clustering.md)を参照。距離源の role
`Dissimilarity` は点数と 2 添字から距離を取得する。現行の必須メソッドの型式では
`int -> int -> float` が `Unsupported(TypeExpression)` になったため `list int -> float`
を用いた。公開の `distance` が添字と対角を扱い、`distance_of` へは昇順の 2 要素を渡す。
分割の記録には `merged_sizes` と `class_sizes` を使い、既定メソッド `.counts` と区別した。

## 計算と核の範囲

[凝集階層法の解説](https://arxiv.org/abs/1109.2378)と
[SciPy の距離更新式](https://docs.scipy.org/doc/scipy/reference/generated/scipy.cluster.hierarchy.linkage.html)
を参照。最近傍をたどり、相互に最近傍になった対を併合する。直前の候補を同順位で優先し、
独立な併合を高さ順に安定整列して内点の番号を振り直す。距離は上三角のみ保持する。
Ward 法は大きい側の距離で規格化したうえで、小さい側の二乗からの増分を計算する。
[DBSCAN](https://scikit-learn.org/stable/modules/clustering.html#dbscan) は
近傍数の集計と中心点からの探索を分け、近傍の隣接行列を保持しない。

[StatisticsClustering.lean](../../lean/Yulang/StatisticsClustering.lean) の
`coarsen` は番号を写像でまとめたときの同群性の保存、`pairs` は併合時の対の数、
`average` と `ward` は距離の漸化式を仮定した等式変形。`relabel` は単射で群番号を
変えたときに同群かどうかの一致が保たれること、`rand` は Rand 指数の分子の恒等式。
`lake build --wfail Yulang.StatisticsClustering` と個別の `lake env lean --trust=0`
で監査した。6 件の依存の和集合は `propext`、`Classical.choice`、`Quot.sound`。
最近傍鎖の正当性、反復の上界、浮動小数点と実行系との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats clustering:: -- --test-threads=2`
  の 5 件が通過。自作型、同順位の結合、2 群の境界点とノイズ、ラベルの変更、不正な距離表を含む。
- [外部照合](../../tools/stats/check_clusters.py) 174 件。距離 17 件、階層 78 件、密度と
  指標 79 件。SciPy の [cdist](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.distance.cdist.html)、
  linkage、cut_tree、cophenet、R の `hclust` と `cutree`、
  [scikit-learn の分割指標](https://scikit-learn.org/stable/modules/clustering.html#clustering-performance-evaluation)
  と DBSCAN を使った。二乗のままでは表せない大小のユークリッド距離も検査した。
- メソッド 30 個と関数の出力を比較した。同順位での木の形の一致は要求しない。
  分割指標では -1 も 1 群。自作の距離の対称性や Ward 法でのユークリッド性は利用側の前提。
