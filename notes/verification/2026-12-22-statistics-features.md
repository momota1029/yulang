# グループ化と特徴量変換（2026-12-22）

[使い方](../../examples/stats/features.md)を参照。群の添字は初出順の水準と元の行番号を保持し、
変換を戻す前に全群の長さを検査する。前処理は 1 行を受け取る関数をレコードに格納して
`Transformer` の既定メソッドで共有する。現在のスクリプト実装では行列を返す型を
role の必須メソッドに直接書くと `Unsupported(TypeExpression)` になる。
推論規則やランタイムの変更はない。回帰の内部の行変換は新しい公開関数名と区別するため
`design_row` に改名した。

## 核の範囲

[StatisticsFeatures.lean](../../lean/Yulang/StatisticsFeatures.lean) の `alignment` は
添字が逆になることを仮定した位置の復元、`chain` は左逆写像の合成、`affine` は
尺度の逆数を与えたときの往復を扱う。`projection` は座標へ戻る写像が左逆なら再構成が
冪等になること、`cutEquality` は自然数の境界と等しい要素数が左右の区間番号の差に
なることを示す。`lake build --wfail Yulang.StatisticsFeatures` と `lake env lean --trust=0`
で個別の公理監査を実施。`projection` は公理依存なし。他 4 件の依存の和集合は
`propext`、`Classical.choice`、`Quot.sound`。グループ添字構築や PCA の数値直交性、
任意のユーザー関数の可逆性、コードと核の対応は未証明。

## 実行した検査

- `cargo test --locked -p yu-core --features syntax --test script_stats features:: -- --test-threads=2`
  が 5 件通過。混在する群、同順位、重なった境界、列積の順序、自作の変換、定数列、
  射影を 2 回適用した結果、大きな行の正規化、列数違反を含む。
- [外部検査](../../tools/stats/check_features.py) は 42 件、追加メソッドと関数の対応は
  26 件が通過。ガイド全体の公開値 411 と型・role 30 を点検し、27 例を実行した。
- 群の復元は [pandas](https://pandas.pydata.org/docs/reference/api/pandas.core.groupby.SeriesGroupBy.transform.html)、
  境界上の振り分けは [NumPy](https://numpy.org/doc/stable/reference/generated/numpy.digitize.html) と照合。
  scikit-learn の [RobustScaler](https://scikit-learn.org/stable/modules/generated/sklearn.preprocessing.RobustScaler.html)、
  [MinMaxScaler](https://scikit-learn.org/stable/modules/generated/sklearn.preprocessing.MinMaxScaler.html)、
  [PolynomialFeatures](https://scikit-learn.org/stable/modules/generated/sklearn.preprocessing.PolynomialFeatures.html)
  は評価用の別の行で比較した。[PCA](https://scikit-learn.org/stable/modules/generated/sklearn.decomposition.PCA.html)
  の比較には各軸の符号に依存しない再構成と分散を用いた。
