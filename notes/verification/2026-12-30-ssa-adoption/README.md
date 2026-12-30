# 閉じた反復の通常実行と短い呼び出しの機械語生成

`syntax` のレジスタ VM に、[継続の引数を使った SSA 評価](../../design/2026-12-30-continuation-arguments.md)
を導入した。配布用の `syntax,pdf` でも追加指定なしで働く。既存の高速経路が処理を進めず、
入口で状態、分岐、再開先と打ち切り先を確定できる範囲が対象になる。
全体の再開回数を制限する言語変更はない。デバッグや要求を個別に追う実行では従来の経路を使う。

64 ビットの `jit` 構成では、短い反復でも、同じ変換結果で計 32,768 回を完了すると
次の呼び出しで機械語生成を試す。打ち切った最後の反復、未実行部分、失敗してやり直す計算は
数えない。履歴の費用は変換結果ごとに1 ワードのカウンタと、短い区間の入口・出口での
定数回の操作。変換結果はプログラムごとに最大 8 件、機械語はスレッドごとに最大 8 件である。
処理する反復数に対する計算量は変わらない。機械語生成は従来どおり明示的なビルド設定で有効にする。

## 1 回の実行で短い関数を 1,024 回呼ぶ

各呼び出しは最大 64 反復。表は予熱後の 1,024 呼び出し分の実行時間の中央値（ms）。
ソースのコンパイルとプロセス起動を除く。旧版は `3352459dd0`、新版はそこに今回の実行系の変更を適用した。
[計測方法](protocol.md)、[初回・再訪の最小値と最大値](paired.txt)、[全 5,424 回の記録](paired.csv)。

| 入力 | 通常 旧 → 新 | JIT 旧 → 新 | 前回の実験版 JIT | Python | Node |
| --- | ---: | ---: | ---: | ---: | ---: |
| [打ち切り](../2026-12-30-ssa-plan-reuse/stop.yu) | 13.768 → 1.969 | 14.448 → 1.532 | 1.857 | 0.927 | 0.019 |
| [効果の応答で状態を更新](../2026-12-30-ssa-plan-reuse/reply.yu) | 85.301 → 4.064 | 84.392 → 1.816 | 4.235 | 5.743 | 0.109 |
| [組の分解と分岐](../2026-12-30-ssa-plan-reuse/product.yu) | 101.579 → 5.315 | 111.854 → 1.320 | 5.932 | 21.543 | 3.450 |

前回の実験版では既に SSA の変換結果を再利用していた。今回の JIT がその版に対して
短縮した比率は順に 1.21 倍、2.33 倍、4.50 倍。Python と Node は同じ整数計算を
関数や局所変数で書いた。組では今回の JIT が両者より短く、打ち切りは両者より長かった。

## 初回の費用と昇格の時点

| 入力 | 実験版 JIT 初回 ms | 今回の JIT 初回 ms | 機械語生成 ms | 生成した実行 |
| --- | ---: | ---: | ---: | --- |
| 打ち切り | 2.048 | 2.019 | 1.143 | 3 回目 |
| 応答 | 4.182 | 4.619 | 1.260 | 初回 |
| 組 | 6.054 | 5.554 | 1.554 | 初回 |

生成した回の実行時間は生成費用を含む。応答の初回は長くなった。6 組の範囲は
3.461～5.692 → 3.559～9.442 ms と重なる。応答と組では 512 呼び出しで 32,768 反復を完了し、
513 回目から機械語で進んだ。次の実行では 1,024 回とも再利用した。
打ち切りでは 16,896 要求のうち 1,024 回は再開しないため、累計への加算は 15,872 回に留まる。
[上限 16,384 回の 2 回目で打ち切る例](early.yu) は 512 呼び出しを 16 回実行しても生成しなかった。

長い `mixed_65536` は 65,536 反復で 131,072 要求を処理した。通常版の再訪は
227.893 → 4.191 ms、JIT は初回 222.302 → 2.007 ms、再訪 224.329 → 0.296 ms。
先頭で打ち切る `first_65536_0_0` の通常版再訪は 7.76 → 8.34 µs で範囲が重なる。
全入力で期待値と一致した。

CLI と同じ入口で [通常版](matrix-coverage-plain.tsv) と [JIT 版](matrix-coverage-jit.tsv) の
選択を別に検査した。10 例すべてレジスタ VM が選ばれ、各例で SSA 変換が 1 回成功した。
この検査に限って入力を名前順に同一プロセスで実行したため、JIT の `single` は直前の
`reply` が生成した機械語を 64 反復すべてで再利用した。個別プロセスで計時した `single` は
機械語を生成せず、すべて直接評価した。

## 日常例では全体の短縮を確認できなかった

[16 例の経路](coverage-plain.tsv) は全例がレジスタ VM で、通常版・JIT 版とも SSA の変換成功、
実行反復、算術失敗は各 0 回だった。次の表は変更後／変更前の時間比の幾何平均。
同じホストで別のビルドも実行中だった。

| 計測 | 通常 実時間 | 通常 CPU 時間 | JIT 実時間 | JIT CPU 時間 |
| --- | ---: | ---: | ---: | ---: |
| [一括](controls.txt) | 1.007 | 1.005 | 1.023 | 1.024 |
| [4 回ずつ交互](interleave.txt) | 1.023 | 1.022 | 0.984 | 0.984 |

一括実行で JIT の `errors` と `harmonic` は各 25% 以上長かった。交互実行での組ごとの
時間比の中央値は 1.008 と 0.972 で、大きな差は再現しなかった。
通常版の `bytes` は交互実行でも 8 組すべて長く、中央値 1.088（1.044～1.364）。
[Callgrind](instructions.tsv) で `bytes` の命令数は 3,160,636 → 3,125,134 で、
この入力では `ssa_loop` の呼び出しも見つからなかった。時間差の原因は未特定。
`concat`、`bfs`、`log` の命令数の差は各 0.2% 以内。`mixed_2048` は 37,866,015 → 1,229,641。

[当初の比較方針と追試理由](plan.md) に対して、計時対象は主比較 294、日常例 32、
交互実行 4、Callgrind 10 の計 340 起動。[計時の合計](meter.tsv) は 349.93 秒。
ビルドと計時外の照合を除く。日常例は [一括の生値](controls.csv) と
[交互実行の各組の中央値](interleave.csv) も収録した。

## 正しさの照合

- release の新旧 × 通常・JIT の 4 構成で [差分検査](verify.sh) を実行。
  既存の 311 + 156 入力と主比較 10 入力で Script、レジスタ VM、観測実行の出力またはエラーを照合した。
  深さ制限の結果は各構成 5,772 件で一致した。主比較 10 入力は `yuami run` の出力も照合した。
  新版では [従来の実験](../2026-12-30-affine-handlers/README.md) の 120 入力の経路の計数とも一致した。
- [境界の 12 例](boundary.py) は [通常版](boundary-plain.tsv) と [JIT 版](boundary-jit.tsv) で
  入力名、反復数、打ち切り数、機械語の反復数を記録した。完了数 32,767 の直後に 0 回完了して
  打ち切る場合は次も直接評価、1 回完了して打ち切る場合は次の 64 回を機械語で処理した。
  [回帰テスト](../../../crates/yu-core/tests/cps_runtime/ssa/promotion.rs) では
  昇格後の引数と初期値の差し替え、整数あふれ時の再実行、直後の再利用も検査した。
- [Wasm 15 例](wasm.txt) は Node 上の Playground の `run` と `rerun`、同じライブラリを使う
  検査用レジスタ VM の初回と再訪の計 60 回で期待値と一致した。ブラウザ UI の検査は含まない。
- `eed69bb907` に実装を載せた時点で、下記の Rust テストが通常版 1,360 件、JIT 版 711 件、
  内部テスト 17 件通過。`--no-default-features` と互換指定 `--features ssa` でも `cargo check` が通った。
  Lean は `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [CI](../../../.github/workflows/lean.yml) の実行例 24 件を確認。
  [`Native.tier`](../../../lean/Yulang/RegisterLoops.lean) の公理依存は `propext` と `Quot.sound`。
  各評価方法と基準の一歩の対応などを仮定した結果であり、Rust 実装全体や閾値の最適性は対象外。

```bash
cargo test --offline --locked -p yu-core --features syntax,pdf --no-fail-fast \
  --test cps_runtime --test script_lists --test script_arrays --test script_list_view \
  --test script_list_ports --test script_reference_annotations --test script_handler_state \
  --test script_casts --test script_nested_columns --test script_patterns \
  --test script_resumed_hygiene --test cli_cps -- --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf,jit --no-fail-fast \
  --test cps_runtime --test script_handler_state --test script_resumed_hygiene -- --test-threads=2
cargo test --offline --locked -p yu-core --features syntax,pdf --lib -- linear::choice \
  cps::program::image::tests cps::program::machine::transfer::tests \
  cps::program::machine::evidence::guards::tests --test-threads=2
```

組版の更新 `2a9cfb1aaa` までを取り込み、実装差分が同一であることを照合した。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked` と
`cargo test --offline --locked -p yu-core --features syntax,pdf,jit --test cps_runtime -- ssa:: --test-threads=2`
を再実行し、対象の 25 件が通過した。
