# 前処理と予測・校正・重要度（2026-12-22）

[ガイド](../../examples/stats/prediction.md)の `Predictor` は 1 行を 1 数値に対応させる。
`regressor` はこの計算を関数として保持する。前処理との合成には各モデルの行関数を使い、
交差検証、校正、列の置換には `predict_one` の実装を使う。
近傍回帰は `knn_regressor` の引数とバッチ計算を保ち、1 行を予測する関数 `evaluate` を保存する。
`neighbor_regressor` にこのフィールドを追加し、`Predictor` を直接実装した。
`regressor` が必要なら `neighbor_predictor` で変換できる。
`knn_estimator` は学習とこの変換を一続きに行う。線形予測子の計算だけは従来の
`predict` から行関数を切り出し、推定時の座標と数値計算を共用した。

## 核の範囲

[StatisticsPrediction.lean](../../lean/Yulang/StatisticsPrediction.lean) の `batch` は行写像の合成、
`heldOut` は訓練位置の値が等しければ訓練関数の結果が一致すること、
`changed`・`unchanged`・`restore` は 1 列への代入と順列の逆写像による復元を扱う。
`rank` は前後の不等式から求める最小の順位、`covered` は残差の上下界と閉区間への所属。
`lake build --wfail Yulang.StatisticsPrediction` と個別の `lake env lean --trust=0` の
公理監査を実行。7 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
分割の生成、実行系との対応、汎化性能や確率的な被覆率の保証はこの証明の対象外。

## 数値検査

- `cargo test --locked -p yu-core --features syntax --test script_stats prediction:: -- --test-threads=2`
  は 6 件。等距離の近傍・予測区間、評価用の行だけに極端な値のある分割、区間の端点、不足する校正件数、未使用列、
  自作モデルを含む。新規の入力保存の検査では `list (list float)` での比較を明示するため、
  整数で書いた試験入力とその期待値を浮動小数リテラルにそろえた。予測 API の入力型と
  同じ型注釈の単独の行列で表示を確認した。既存の型推論と表示の変更はない。
- [外部比較](../../tools/stats/check_prediction.py)は計 182 件。scikit-learn の
  [学習処理の合成](https://scikit-learn.org/stable/modules/generated/sklearn.pipeline.Pipeline.html)
  と[分割ごとの予測](https://scikit-learn.org/stable/modules/generated/sklearn.model_selection.cross_val_predict.html)
  に対して 8 通りの回帰を各 8 件比較。標準化の有無それぞれで `knn_regressor` と
  `knn_estimator` の両方を検査した。
  [個別の曲線と部分依存](https://scikit-learn.org/stable/modules/generated/sklearn.inspection.partial_dependence.html)
  および[順列による重要度](https://scikit-learn.org/stable/modules/generated/sklearn.inspection.permutation_importance.html)
  は計 30 件。順列は Yulang と同じ初期値で Python 側でも作り、損失の増分、列ごとの平均・
  母標準偏差、入力の保存、乱数の継続を検査した。
- 残り 88 件は独自の `Predictor` による
  [split conformal](https://arxiv.org/pdf/2107.07511) の絶対残差の順位、区間、被覆割合と
  [Winkler スコア](https://otexts.com/fpptr/distaccuracy.html) を NumPy の直接計算と比較。
  4、10、24、39 行の校正集合で、最大の有限な水準 `n/(n+1)` も調べた。
- 追加の既定メソッド 16 個、ガイド 3 例と実行ファイルを検査した。
