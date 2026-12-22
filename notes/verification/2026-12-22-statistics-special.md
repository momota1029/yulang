# 正の形状パラメータをとる特殊関数（2026-12-22）

[関数の入口](../../lib/std/stats/special.yu)と[ガイド](../../examples/stats/README.md)を参照。
[漸近展開](https://dlmf.nist.gov/5.11)と[ポリガンマ関数の漸化式](https://dlmf.nist.gov/5.15)
を使い、引数が 12 より小さい領域をシフトした。ガンマ分布の形状推定用には
`log(x)−ψ(x)` を差のまま展開した。`digamma`、`trigamma` はこの範囲での実数値に限る。

公開前の境界検査で `log_beta 5e-324 2` の比、`log_beta 1e308 1e308` の和が
先にオーバーフローするケースを確認した。対数に分解してから求める。
前者は B(x,2) = 1/(x(x+1))、後者は −2x log 2 に対して O(log x) の補正となる。
また最小の正の数の `digamma` では逆数があふれた場合の無限大同士の差を避け、
負の無限大を返す。結果が binary64 の範囲に入ることまでは保証しない。

- [StatisticsSpecial.lean](../../lean/Yulang/StatisticsSpecial.lean) の `gap`、`beta` は
  仮定した漸化式の変形、`normalization` は共通加数の相殺。
  `lake build --wfail Yulang.StatisticsSpecial` と個別の `lake env lean --trust=0` で
  3 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  解析的な恒等式、漸近展開、誤差限界、実行系との対応は未証明。
- `cargo test --locked -p yu-core --features syntax --test script_stats laws:: -- --test-threads=2`
  が 7 件、同様に `distribution_boundaries` が 1 件通過。
- [`special_functions` と `boundaries`](../../tools/stats/check_distributions.py)を合わせて 21 件。
  18 点の入力で SciPy と比較し、シフト境界、小さい引数の漸近形、対数ベータの極端な比と和を検査した。
