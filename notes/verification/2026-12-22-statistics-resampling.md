# 再標本化と全配置検定（2026-12-22）

[利用法と例](../../examples/stats/resampling.md)を参照。`bootstrap_result` は
`Observations` を実装し、反復値を一般の観測列と同様に扱う。
`std::stats::sample` の抽出、種の検証、モンテカルロ検定の内部処理を共用する。

## 核の範囲

[StatisticsResampling.lean](../../lean/Yulang/StatisticsResampling.lean) を
`lake build --wfail Yulang.StatisticsResampling` と個別の `lake env lean --trust=0`
で監査した。8 件の依存の和集合は `propext`、`Classical.choice`、`Quot.sound`。
`aligned` は同じ添字列から 2 列を取り出すときの対の保存、`moving` と `circular` は
ブロック添字の範囲、`swap` は同じ対を 2 度交換したときの復元、`observed` は
条件を満たす 1 件を先頭に加えたリストの件数を扱う。`reflect`、`corrected`、
`unadjusted` は基本区間の反射、ジャックナイフの偏り補正、BCa の両補正が 0 の場合の等式。
列挙の網羅性、確率分布、区間の被覆率、浮動小数点や Rust との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats resampling:: -- --test-threads=2`
  の 5 件。一定の差の検査では組ごとに差を取ってから平均した。平均を 2 回丸めてから
  引くと、1 行除外した標本の差に約 4e-16 のずれが出るため。期待値は 1 を維持した。
- [外部照合](../../tools/stats/check_resampling.py)は計 125 件。Python 側で添字列を再現し、
  [SciPy の bootstrap](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.bootstrap.html)
  に反復値を渡し直して 1 列と対応する 2 列の区間を比較した。`--r-packages` で
  [R の正規近似区間](https://stat.ethz.ch/R-manual/R-devel/library/boot/html/boot.ci.html)
  （boot 1.3-32）も比較した。BCa の端点には他の区間と同じ線形補間の分位点を使う。
- ブロック、層、重み、独立 2 群は Python による添字の復元と比較した。小標本では
  組合せと直積を全列挙し、[SciPy の permutation_test](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.permutation_test.html)
  と両側確率を比較した。片群 1 件の 2 例は SciPy が受け付けないため、全配置における順位を使った。
  既存の乱数検査 15 件と `Resampling` の追加メソッド 21 個も通過した。
- 全列挙は呼び手の上限で制御する。コールバックがすべての標本と除外標本で定義される必要がある。
  層別・ブロック・重み付き抽出用の加速係数を推定する機能は含まない。
