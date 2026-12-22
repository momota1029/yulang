# 分類器と予測の評価

ラベルは文字列、説明変数は 1 行 1 観測の数値行列にする。分類器が返す確率の列は学習時の
ラベルの初出順。この順を `fit.class_levels` で取り出し、新しいデータを評価するときも引き継ぐ。

## 分類と近傍回帰　`std::stats::learners`

`std::stats::methods` の `Classification` と `Evaluation` を使う例。

```yulang
use std::stats::methods::*

my rows = [[1],[2],[3],[7],[8],[9]]
my labels = ["西","西","西","東","東","東"]
my test = [[1],[4],[8]]
my actual = ["西","東","東"]
my fit = rows.gaussian_nb labels
my ps = fit.predict_proba test
say fit.summary
say: fit.predict test
say: actual.multiclass_log_loss fit.class_levels ps
say (actual.classification_report (fit.predict test)).cells
```

| 関数 | 戻り値と計算 |
| --- | --- |
| `knn_classifier k rows labels` | `neighbor_classifier`。ユークリッド距離で上位 k 行の等重み投票 |
| `knn_regressor k rows y` | `neighbor_regressor`。同じ k 行の目的変数の平均 |
| `neighbor_indices k rows test` | 評価行ごとに学習行の添字を距離順で返す。等距離では学習行の順を保つ |
| `nearest_centroid rows labels` | `centroid_classifier`。クラス平均までの距離が最小のラベル |
| `gaussian_nb rows labels` | `gaussian_classifier`。クラス比率とクラス・列ごとの平均、母分散を使うガウス・ナイーブベイズ |
| `gaussian_nb_smoothing amount rows labels` | 学習表の列ごとの母分散の最大値 × `amount` を各分散に足す。既定は `1e-9`。補正後も分散ゼロのときは計算を止める |

モデルは `fit.summary` で学習件数・列数などを確認できる。`fit.predict test` で予測し、
`fit.score test actual` で分類の正解率または回帰の決定係数を得る。近傍モデルには
`.neighbors`、近傍分類器とガウス分類器には `.predict_proba`、ガウス分類器には
`.predict_log_proba` もある。近傍は各評価行について全学習行の距離を並べ替える。

近傍回帰には `knn_regressor` を使う。`neighbor_regressor` は学習データから作る行関数も
保持する。`std::stats::prediction` を開くと `Predictor` として 1 行ずつ予測できる。
[交差検証、校正、予測区間の例](prediction.md)も参照。

`Classifier` はラベルの個数 `nclasses` と列番号から名前を求める `class_name` を要求する role。
外部で得たスコアも `class_levels` と `decode_predictions` で同じ順に読める。

```yulang
use std::stats::learners::*

struct scorer {names:list str} with:
    impl Classifier:
        pub s.nclasses = builtin::length s.names
        pub s.class_name i = s.names[i]
my model = scorer {names:["z","a"]}
say: class_levels model
say: decode_predictions model [[4,1],[2,3],[0,0]]
```

## 多クラスの評価　`std::stats::classification`

- `confusion_matrix actual predicted` の `cells` は行が正解、列が予測。`levels` は正解の初出順、
  続いて予測だけに現れたラベルの初出順。`classification_accuracy` は正解率を返す。
  `std::stats::group` の `label_codes levels keys` は既知のラベルを 0 始まりの番号に変換する。
- `classification_report` はクラスごとの `support`、`precision`、`recall`、`f1` と、
  等重みの `macro`、正解の件数による `weighted` を返す。分母ゼロのクラスの値は 0。
  `balanced_accuracy` は正解に現れたクラスだけの再現率の平均。`kappa` と `matthews` は
  それぞれ Cohen の κ と多クラスの Matthews 相関係数。分母ゼロなら `nil`。
- `class_labels levels scores` と `top_k_accuracy k levels actual scores` はスコア降順、
  同点なら先の列を優先。確率に直す場合は各行に `softmax` または `log_softmax` を適用する。
  `cross_entropy_logits levels actual scores` はロジットから直接計算し、確率が 0 に丸まる影響を避ける。
- `multiclass_log_loss levels actual ps` は正解確率の負の自然対数の平均。0 は無限大に寄与する。
  `multiclass_brier` はクラスについて二乗誤差を合計した後、観測について平均する。
  `multiclass_roc_auc` は各クラス対残りの `auc` と `macro`、`weighted` を返す。
  各クラスに正例と負例が必要。3 関数とも確率の各行の合計は 1 とする（許容差 `1e-10`）。

## 二値のしきい値と校正　`std::stats::metrics`

```yulang
use std::stats::methods::*

my y = [0,1,0,1,1,0]
my p = [0.2,0.7,0.1,0.8,0.5,0.5]
my roc = y.roc_curve p
say (roc.fpr, roc.tpr, roc.fpr.auc roc.tpr)
say: y.precision_recall_curve p
say: y.calibration_curve 4 p
say: y.fbeta_threshold 1 p
```

`threshold_counts` はスコアがしきい値以上の行を陽性にする。異なるスコアごとに一度だけ数え、
降順の `thresholds` と真陽性数 `tp`、偽陽性数 `fp` を返す。`roc_curve` は先頭に
しきい値 +∞、座標 (0,0) を追加する。`precision_recall_curve` のしきい値は昇順で、
最後の適合率 1・再現率 0 に対応するしきい値はない。`auc xs ys` は横軸が単調な点列の
台形積分。適合率・再現率曲線の台形積分と階段状に積分する `average_precision` は区別する。

`fbeta_threshold beta y scores`、`youden_threshold y scores` は観測したスコアのうち
Fβ または Youden 指数を最大にするしきい値と指標値を返す。同点なら高いしきい値を採用する。
しきい値の選択には最終評価と別の標本を使う。`calibration_curve bins y ps` は [0,1] を
等幅・右閉に分け、0 は最初の区間に含める。空の区間を除き、件数、予測確率の平均、陽性率、
件数で重み付けした絶対差の平均 `ece` を返す。

[分類例](classification.yu) と、[R のアヤメの表を使う例](iris.yu)も参照。
後者は 5 行ごとに 1 行を評価に取り分け、学習行で標準化の係数を求める。

```sh
Rscript --vanilla -e 'write.csv(datasets::iris,"iris.csv",row.names=FALSE)'
target/release/yulang run examples/stats/iris.yu -- iris.csv
```
