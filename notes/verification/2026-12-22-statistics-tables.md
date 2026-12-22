# 統計用の表と評価データの分割

[操作例と入力の取り決め](../../examples/stats/preparation.md)、
[店舗ごとに訓練と評価を分ける例](../../examples/stats/preparation.yu)を参照。

## 核での扱い

[統合設計](../design/2026-12-15-unified-inference.md) §6、§8 以降の解決済みの式のうち、
配列、添字、更新、反復、クロージャとレコードを使う。結合・補完・交差検証はどれもライブラリの操作である。
[メソッド](2026-12-22-statistics-methods.md)と同じく、表専用の型規則は持たない。

[StatisticsTables.lean](../../lean/Yulang/StatisticsTables.lean) は
`lake build --wfail Yulang.StatisticsTables` と個別の `lake env lean --trust=0` で検査し、
[Audit.lean](../../lean/Audit.lean) に公理の出力を加えた。

- `join_eq` は右の一致行を元の順で全件返す索引を仮定する。左行ごとの索引参照を連結すると、
  直積から一致行だけを選んだ列に重複と順序を含めて等しい。
- `observed` は補完後も観測行の値が変わらないこと、`train_only` は任意の列と集計関数で
  訓練位置の値が同じなら、その位置で推定した値も同じことを述べる。
- `holdout` は分割番号による訓練集合と評価集合の所属条件を述べる。
  `cycle` は正の分割数 `k` と任意の開始点から続く `k` 個の位置の剰余が互いに異なることを述べる。
- `join_eq` と `cycle` は `propext`、残りは `propext` と `Quot.sound` に依存する。
  CSV の構文、ハッシュ表・乱数・分割処理の実装全体や、外部状態を読むコールバックは対象外である。

## 参照と検査

- [pandas の結合](https://pandas.pydata.org/docs/reference/api/pandas.DataFrame.merge.html)、
  [tidyr の横長変換](https://tidyr.tidyverse.org/reference/pivot_wider.html)を参考にした。
  右にだけある行を右の順で末尾に足す。空欄は文字列として一致する。多対多の重複を落とさない。
- [pandas の補間](https://pandas.pydata.org/docs/reference/api/pandas.DataFrame.interpolate.html)
  の内側のみの線形補間、[SimpleImputer](https://scikit-learn.org/stable/modules/generated/sklearn.impute.SimpleImputer.html)
  の平均・中央値、[StratifiedKFold](https://scikit-learn.org/stable/modules/generated/sklearn.model_selection.StratifiedKFold.html)
  の層と全体での件数差を参照した。乱数列そのものは標準ライブラリのものを使う。
- `cargo test --locked -p yu-core --features syntax --test script_stats preparation -- --test-threads=2`
  で[順序・重複・欠損・評価行・失敗の 5 件](../../crates/yu-core/tests/script_stats/preparation.rs)が通った。
  [check_preparation.py](../../tools/stats/check_preparation.py) で 37 項目を検査した。
  このうち 15 項目は分割の性質、7 項目は pandas と CSV 読み戻し、15 項目は補完・予測と評価。
  `compare.py` の `--sklearn` で pandas と scikit-learn の照合が有効になる。
