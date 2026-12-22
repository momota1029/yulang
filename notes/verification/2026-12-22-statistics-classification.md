# 統計ライブラリの分類器・評価指標（2026-12-22）

対象は [分類と評価](../../examples/stats/classification.md) の公開関数とメソッド。
ラベルの初出順を維持し、評価時に未知の正解ラベルを推測しない。型付きの `Classifier` が
持つ情報はクラスの個数と名前。推定や予測の型は各モデルが決める。新しい言語規則はない。

## 核の範囲

[StatisticsClassification.lean](../../lean/Yulang/StatisticsClassification.lean) の
`tie` はしきい値と同点ブロック、`partition` は述語とその否定による件数の和、
`relabel` は単射のラベル変換による混同行列の各要素の保存、`brier` は 1 要素分の
二乗誤差を扱う。`lake build --wfail Yulang.StatisticsClassification` と
`lake env lean --trust=0` での 4 件の公理監査を実行。依存の和集合は
`propext`、`Classical.choice`、`Quot.sound`。予測精度、浮動小数点の誤差限界、
Yulang の実装と核との対応までを示すものではない。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats classification -- --test-threads=2`
  で 5 件が通過。自作分類器、同距離・同票、予測だけに現れるクラス、分母ゼロ、極端な
  ロジット、誤った確率行やラベルの拒否を含む。
- [参照値検査](../../tools/stats/check_classification.py) の `curves`、`classifiers`、`iris`
  の計 52 件と、メソッド対関数の追加 27 件が通過。R の `datasets::iris` を一時 CSV に書き、
  学習 120 行だけで標準化した。評価 30 行のうち正解はガウス分類器・近傍分類器が各 29、
  重心分類器が 25。ガウス分類器の対数損失は約 0.114948。近傍の同点規則は NumPy の
  stable sort で検査した。性能の一般化や優劣の判断には用いない。
- ガイドの公開値 363、型・role 24、実行例 21 件を検査し、ファイル入力不要の例 12 件を
  CLI と Playground Wasm の初回および再実行で比較した。

scikit-learn の [ROC](https://scikit-learn.org/stable/modules/generated/sklearn.metrics.roc_curve.html)
は中間点を落とさず、
[PR](https://scikit-learn.org/stable/modules/generated/sklearn.metrics.precision_recall_curve.html)
は末尾の点まで、[校正](https://scikit-learn.org/stable/modules/generated/sklearn.calibration.calibration_curve.html)
は等幅区間で比較した。[分類指標](https://scikit-learn.org/stable/modules/generated/sklearn.metrics.classification_report.html)
は分母ゼロを 0 とし、
[ナイーブベイズ](https://scikit-learn.org/stable/modules/generated/sklearn.naive_bayes.GaussianNB.html)と
[近傍分類器](https://scikit-learn.org/stable/modules/generated/sklearn.neighbors.KNeighborsClassifier.html)
の確率は比較前に列順を合わせた。
