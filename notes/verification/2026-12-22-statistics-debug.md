# 統計モジュールをデバッグビルドに組み込む検査（2026-12-22）

[統合検査](2026-12-22-statistics-integration.md)の後、`4b54332f41` の
[Callback correspondence](https://github.com/momota1029/yulang/actions/runs/50987321414)
で、再生前の CLI ビルドが `distance.yu:4135..4136 NestingTooDeep` で停止した。
手元の開発用ビルドは `CARGO_PROFILE_DEV_DEBUG=0` を指定していた。
これを外して [CI と同じコマンド](../../.github/workflows/visibility.yml)を使うと再現した。
[構文解析の上限](../../crates/yu-syntax/src/nesting.rs)はネイティブ環境でスタックの使用量
（256 KiB）を測るため、同じ入れ子でもビルドによって結果が変わり得る。

`prelude` と `testing` の演算子環境を使い、通常のデバッグビルドで `parse_file` の
`structural_recoveries` を個別に調べた。距離行列の検査、Shapiro–Wilk の補正多項式 2 箇所、
生存分析の不一致ペアの集計で式が深かった。途中値に名前を付け、数値演算の順序を保った。
構文解析の上限とコンパイラは変更していない。修正後に統計の配布ファイル 50 個と
`examples/stats` の実行例 29 本で構文回復は 0 件だった。

```sh
unset CARGO_PROFILE_DEV_DEBUG
cargo build --locked -p yu-core --features syntax --bin yulang
for group in clustering:: normality:: survival::; do
    cargo test --locked -p yu-core --features syntax --test script_stats "$group" -- --test-threads=2
done
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
```

- rustc 1.100.1 で上記が通過。対象の Rust テストは各 5 件、計 15 件。
  `examples/stats/{clustering,normality,survival}.yu` は修正前の release 版と
  修正後のデバッグ版で標準出力のバイト列が一致した。
- `tools/stats/compare.py` の `Suite` に修正後のデバッグ版を指定した。
  `check_clustering.distances` と `check_survival.concordance_pairs` の計 41 件、
  `check_normality.normality`（R と追加パッケージを有効化）の 272 件が通過した。
  統合検査の全項目の再実行は含まない。
- `lean/` で `lake build --wfail Yulang.StatisticsNormality Yulang.StatisticsSurvival` が通過。
  `lake env lean --trust=0` で 2 件の `#print axioms` を確認した。
  `Normality.correction` は可換環上で多項式を展開する。依存は `propext`、
  `Classical.choice`、`Quot.sound`。`Survival.updateCounts` は並びが下の人数と
  同値の人数の和が総数以下なら、3 分類の増分の和が総数になることを自然数上で扱う。
  依存は `propext`、`Quot.sound`。浮動小数点の丸めやパーサーのスタック使用量は対象外。
