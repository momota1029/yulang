# 再帰データの検査と式の変換時のスタック

2026-12-24、Linux x86_64、rustc 1.100.1。対象は初回のソース変換を含む
`rectangular::delayed_matrix_and_its_transpose_use_both_scans`。144 行 4 列の
行列とその転置を別のブロック幅で処理し、実行経路、走査数、四つの特異値を確認する。

## 最初の失敗

`853776e684..81cbc2028e` で複数の子、リスト、オプション、型引数のある
再帰データを変更した。手元の `syntax,pdf,jit,cps-experiment` は 4,168 件成功
（35 件除外、うちフォントを用意して別途 21 件成功）、`syntax,pdf` は 2,973 件成功
（20 件除外）。この一括検査では `RUST_MIN_STACK=33554432` とデバッグ情報の省略を
使った。[GitHub の通常のテスト](https://github.com/momota1029/yulang/actions/runs/51514188489/job/159202487052)
では行列の検査がスタック不足で中断した。Core、Lean、Pages は成功した。

## 再現と対処

手元でも `RUST_MIN_STACK` とプロファイル設定を外し、`cargo test --locked -p yu-core
--features syntax --test cps_runtime -- rectangular::delayed_matrix_and_its_transpose_use_both_scans
--exact` で同じ中断を再現した。再現時のデバッガでフレーム間のスタックポインタの差を
集計すると、`emit_expression` は 83 段で約 398 kB、`apply_chain` は 19 段で約
220 kB、`supply_in` は 31 段で約 154 kB だった。実行時の言語の再帰上限は変更しない。

式の種類と演算子の振り分け、引数の供給で、通らない分岐の一時領域が再帰する経路に
残らないよう処理を関数に分けた。短絡、遅延評価、戻り先の解決、部分適用とコールバック
保護の順序を維持した。核の項・型規則・実行規則には変更がない。

同じテストを修正後の実行ファイルで、スタック 1,408、1,472、1,536、1,600、1,664、
1,792、1,920、2,048 KiB で一回ずつ実行して通過した。測定は最小値の探索ではなく、
この入力に対する余裕の確認に限る。今後の回帰検査のため既存の検査本体を 2 MiB の
専用スレッドで実行する。出力、許容誤差、走査数の期待値は維持した。

その後 `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
`syntax` の `cli_cps` 60 件、`cps_runtime` 358 件、`script_resumed_hygiene` 26 件、
`script_rows` の `two_arrow_inputs`、`stage_choices`、`recursive_tags::` 計 38 件が成功した。
他のプラットフォームや、これより深い任意の式での上限は未測定。
