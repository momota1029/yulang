# 多変量分布と判別分析の照合（2026-12-22）

[入力と使用例](../../examples/stats/vectors.md)を参照。
[多変量正規分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.multivariate_normal.html)
と[多変量 t 分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.multivariate_t.html)
は正定値行列を対象とする。密度と標本生成には同じ三角因子を使う。
[正規分布の条件付け](https://www.statlect.com/probability-distributions/multivariate-normal-distribution-partitioning)
は観測した部分の行列を別途分解し、残差と交差共分散を前進代入で変換する。
[t 分布の条件付け](https://arxiv.org/pdf/1604.00561)では観測成分数 q、自由度 ν、
観測部分のマハラノビス距離の二乗 r に対し、Schur 補行列を (ν+r)/(ν+q) 倍する。
多変量の累積確率、退化分布は含めない。

共分散の分母の違いを明示する。
[R の LDA](https://stat.ethz.ch/R-manual/R-devel/library/MASS/html/lda.html)
と [QDA](https://stat.ethz.ch/R-manual/R-devel/library/MASS/html/qda.html) は
`method="moment"` と `"mle"` を別々に比較した。
[scikit-learn 1.9 の変更](https://scikit-learn.org/stable/whats_new/v1.9.html)
により既定の SVD 解法は最尤推定の分母を使う。初回の照合でクラス確率に差が出たため、
1 変量のデータについて分母ごとに正規密度を直接計算し、違いを確認した。
当初の `lda` と `qda` を維持し、`lda_mle` と `qda_mle` を追加した。
検査では使用中の scikit-learn の版に対応する関数を選ぶ。旧版の実行は未検査。

## 核の範囲

[StatisticsVectors.lean](../../lean/Yulang/StatisticsVectors.lean) の `color`・`schur`・
`condition` は 2 変量での分解、行列式、二次形式の平方完成。`studentScale` は t 分布の
尺度係数の等式からの変形、`commonQuadratic` は共通の 2 次係数の相殺、
`normalize` は重みの一様な拡大と正規化、`marginal` は添字による部分行列の合成。
`lake build --wfail Yulang.StatisticsVectors` と個別の `lake env lean --trust=0` の監査で
7 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
一般次元の条件付き密度や標本の分布、数値精度、実行系との対応は証明範囲外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats vectors:: -- --test-threads=2`
  は 6 件、同じコマンドの `discriminant::` は 4 件。遠い裾での対数密度、訓練時のクラス順、
  定義できない共分散、特異な入力、未観測成分なし、事前確率の変更などを検査した。
  文字列リストの新規テストは [既存の Classifier 検査](../../crates/yu-core/tests/script_stats/classification.rs)
  と同じく、`say` の表示と区別して式の戻り値の引用符を含めた。分類の期待順は変更していない。
- [多変量分布の比較](../../tools/stats/check_vectors.py)は 172 件。
  2・4・7 変量の 3 分布で周辺・条件付き・線形変換を含め、条件付き密度は
  同時密度と周辺密度の比からも確認した。生成では Python で正規乱数を再現し、
  SciPy のカイ二乗分位点と NumPy の行列分解を使い、分割したバッチの継続を比較した。
- [判別分析の比較](../../tools/stats/check_discriminant.py)は 104 件。
  scikit-learn 1.10.0 と 72 件、縮小推定を SciPy の多変量正規密度と 16 件、
  R 4.5.2 と MASS 7.3-65 で `iris` の 120 行を訓練に使い、残る 30 行のクラス確率と
  正解率を 2 推定法・2 モデル・2 種の事前確率で計 16 件比較した。
- ガイドの 4 例、実行ファイル 2 本、既定メソッドの追加 10 個を検査した。
