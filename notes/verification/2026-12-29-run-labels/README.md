# 名前付きの列と追加フィールドを持つレコードの回帰検査

[並べ替えと順位](../2026-12-29-order-and-ranks/plan.md)の統合検査中、
`script_stats` 650 件中 647 件が通り、次の 3 件が失敗した。

- `bioc_vectors::typed_runs_align_before_masking_and_coalesce_after_selection`
- `survival::a_custom_curve_and_a_fitted_step_curve_share_grid_and_conditional_queries`
- `survival::time_order_bounds_and_comparability_are_checked`

## 切り分け

`f5e693f27d` では対象の 6 件が通った。`09cd6eb06d` のクリーンビルドで
`typed_runs_align` が失敗した。両者の間の `crates/yu-core/src` の変更は
`d04886be85` のみ。生存曲線の問い合わせも同じ境界で、期待した数値や
追跡期間の検査に達する前に型不一致で終了した。`52d543ec4e` を含め、今回の
並べ替えの最適化を適用していない状態でも再現した。

- `label_rle` に `record {lengths, values}` が要求された。
- `step_curve` に `record {survival, times}` が要求された。

[型の仕様](../../../spec/04-types.md) §4.3 と
[メソッドの解決](../../../spec/06-roles.md)に従う。名前付きの構造体は名前で
区別され、未知の受け手で解決できなかったフィールド参照からはレコードの制約が生じる。

## ライブラリでの修正

[SeriesValues](../../../lib/std/stats/dataframe.yu) に合わせ、
[fold_runs](../../../lib/std/bioc/vectors.yu) の `RunValues` と `RunLengths`、
[restricted_mean](../../../lib/std/stats/survival.yu) の `StepTimes` と
`StepProbabilities` に、名前付きの型と開いたレコードの実装をそれぞれ置いた。
メソッドはモジュール内で使う。列の型は関連型に残し、各列は走査前に一度読む。
整数、実数、真偽値、ラベルの 4 種類と生存曲線、余分なフィールドのあるレコードを
回帰例に加えた。推論器や言語仕様への変更はない。未知の受け手へのアクセス全般の
推論を検証したものではない。

[連長の例](../../../crates/yu-core/tests/script_stats/bioc_vectors.rs)と
[生存曲線の例](../../../crates/yu-core/tests/script_stats/survival.rs)で関連 12 件を検査した。
`2b6e0a0cfd` に今回の変更を載せた状態で、追加 2 件を含む `script_stats` 全 652 件も通った。

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cargo test --locked -j1 -p yu-core --features syntax,pdf --test script_stats -- bioc_vectors:: survival:: --test-threads=2
cargo test --locked -j1 -p yu-core --features syntax,pdf --test script_stats -- --test-threads=2
```
