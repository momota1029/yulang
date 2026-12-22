# 生存曲線・競合リスク・順位の評価（2026-12-22）

[ガイドと例](../../examples/stats/survival.md)を参照。`kaplan_meier` のレコードは維持し、
`as_survival_curve` で `SurvivalCurve` を実装する階段関数を作る。点ごとの区間は
Greenwood 分散と二重対数変換を使う。制限平均生存時間は観測区間を後ろからたどり、
各イベントから上限までの面積を累積して分散項を計算する。二乗和は尺度をそろえてから足す。
C-index は時刻の逆順に、同時刻の打ち切りの登録、イベントの評価、イベントの登録に分ける。
リスクスコアの順位に対応する個数の木で、比較対を列挙せず一致と同点を数える。

## 核の範囲

[StatisticsSurvival.lean](../../lean/Yulang/StatisticsSurvival.lean) の
`risk` と `comparable` は同時刻を含めた人数と比較対の等式、`ties` は
予測の向きを逆にしたときの同点の重み、`area` と `greenwood` は一定の段を
分けたときの面積と 2 区間の分散の恒等式。`incidence` は 2 原因に配分したときの
質量保存、`conditional` は中間の確率の逆数を仮定した積の等式。
`lake build --wfail Yulang.StatisticsSurvival` と個別の `lake env lean --trust=0` で監査した。
7 件の依存の和集合は `propext`、`Classical.choice`、`Quot.sound`。
独立な打ち切り等の確率的仮定、漸近分散の導出、有限精度計算や Rust との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats survival:: -- --test-threads=2`
  の 5 件とガイドの 3 例、従来の実行例への追記、メソッド 14 個を検査した。
  追加したテストの分位点の期待値には既存の `roots` と同じ `opt::nil`、`opt::just` の表記を使う。
  `say` が表示する修飾なしの名前と区別した。構文・評価は変更していない。
- [外部照合](../../tools/stats/check_survival.py) は 90 件。
  Python の全組合せによる比較 24 件と、R survival 3.8-6 の
  [survfit](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/survfit.formula.html)、
  [制限平均](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/print.survfit.html)、
  [concordance](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/concordance.html)
  による照合と区間等の計算 66 件。従来の SciPy 比較 8 件も通過した。
- 時刻は浮動小数点の等値で同時刻とした。S が 0 または 1 のときの点ごとの区間は
  両端をその値にするライブラリの規約として個別に検査した。区間打ち切りや遅延登録は含まない。
