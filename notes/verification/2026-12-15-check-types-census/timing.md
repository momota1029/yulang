# 演算と impl の前提を一般化した時点の推論時間

2026-12-15 · `301c0cfdf` と `dfde69286`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
入口統合直後の計測は `ff1e37594` の同じパスにある。

## 既存の成功と新たに表示できた型

通常 CLI の `check --types` で入力の相対パスとバイト列を照合した。
両ビルドで、基準版の `ok` 196件は標準出力が一致した。`ok_ellipsis` 10件のうち
6件は同一、4件は型全体の `…` が埋まった。名前、順序、既知の型、改行を保持した。
CSV の `improvements` に行番号、名前、変更前と変更後の型を記録した。
今回の仕様変更に伴う集計外の型の差とテストの変更は [検証範囲](integration.md) に記載した。

| 指標 | 基準 | 開発 | 最適化 |
|---|---:|---:|---:|
| 全ての公開型を表示できた入力 | 196 | 223 | 227 |
| 省略の残る入力 | 10 | 6 | 6 |
| 成功合計 | 206 | 229 | 233 |
| runtime 原文のうち省略なし | 42 | 51 | 53 |
| examples 原文のうち省略なし | 20 | 21 | 21 |

開発ビルドだけで `file_text_with_nested_cross_file.yu` と
`file_text_with_nested_state_var.yu` の原文と整形版が構文エラーになった。
[構文解析の上限](../../../crates/yu-syntax/src/nesting.rs)はスタック消費量で決まる。
この4件の差の原因は確定していない。

## 区間ごとの変化

各入力の最適化ビルド3試行の中央値を合計した。

| 旧版 → 変更後 | 入力数 | 旧版 ms | 変更後 ms | 中央値が増加 | 試行範囲が重ならず増加 |
|---|---:|---:|---:|---:|---:|
| ok → ok | 196 | 53.737 | 60.108 | 128 | 44 |
| ok_ellipsis → ok | 4 | 1.334 | 1.592 | 4 | 2 |
| ok_ellipsis → ok_ellipsis | 6 | 1.140 | 1.249 | 3 | 0 |
| error → ok | 27 | 5.501 | 19.333 | 27 | 25 |
| error → error、区間に到達 | 313 | 58.718 | 81.650 | 206 | 101 |
| error → error、未到達 | 64 | — | — | — | — |

- 既存成功196件の合計は11.86%増。旧版で最初の経路だけで成功した22件は
  合計0.385 ms から4.240 ms になり、増加分の約61%を占めた。新しい入口は
  [標準の関数](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)と
  [利用側の式](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  にも制約を生成する。開いた求解が4–13回に増え、22件全てで試行範囲が離れた。
- 以前から一般の経路に進んだ174件は53.352 ms から55.868 ms。
  試行範囲が離れて増加した22件のうち18件で開いた求解が増えた。
  残る4件は一般の処理が最も増えた。うち3件は計数値が変わらず、整形版の
  `state_handler_escape_repro.yu` は開いた require が18から17に減った。
  この4件の時間差の原因は確定していない。
- 省略が消えた2例は原文と整形版の両方で追加の制約を解く。
  `listen` を含む例は flow が23から39、include が20から40に増えた。
  `total_amount` を含む例は flow が57から91、include が58から101に増えた。
- 新規成功27件のうち24件はファイル操作を扱い、従来の拒否位置を通過して
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  に進む。残る3件は spec のレコード表示2件と型注釈1件である。失敗のままの入力でも
  診断が変わった場合は同量の仕事を比較できない。
- 中央値が増加しても試行範囲が重なった196件のうち92件は計数値が同じだった。
  3回の測定では小さな差を特定の変更に帰属できない。CSV はその場合も測定値を残す。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/06_undet_once.yu` | 327.7 | 445.1 | open | 4 → 5 |
| `main__examples/08_types.yu` | 24.4 | 220.1 | general | 1 → 7 |
| `main__examples/10_effect_handler.yu` | 335.3 | 451.1 | general | 6 → 8 |
| `main__examples/13_console.yu` | 54.3 | 178.7 | general | 0 → 6 |
| `main__examples/realm-band-cache/main.yu` | 25.9 | 314.1 | general | 1 → 9 |
| `main__examples/realm-band-cache/math/consts.yu` | 5.3 | 152.9 | general | 0 → 4 |
| `main__examples/realm-band-cache/render.yu` | 18.7 | 140.9 | general | 1 → 5 |
| `main__examples/showcase.yu` | 733.6 | 861.4 | general | 8 → 11 |
| `main__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 214.6 | 235.9 | general | 5 → 7 |
| `main__tests_yulang_regressions_runtime/instant_duration_debug.yu` | 403.7 | 488.3 | general | 6 → 8 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 396.1 | 486.2 | open | 4 → 5 |
| `main__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 286.8 | 401.7 | open | 6 → 10 |
| `main__tests_yulang_regressions_runtime/result_propagation.yu` | 218.0 | 292.0 | general | 4 → 7 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.1 | 246.0 | general | 0 → 7 |
| `migrated__tests_yulang_regressions_runtime/file_mock_text_with_rollback_on_error.yu` | 362.7 | 389.9 | general | 6 → 7 |
| `playground/yulang2-identity-island.yu` | 21.9 | 228.2 | general | 0 → 11 |
| `playground/yulang2-named-defaults.yu` | 261.9 | 428.2 | open | 5 → 11 |
| `playground/yulang2-ordinary-islands.yu` | 38.9 | 224.5 | general | 0 → 13 |
| `spec/01-lexical__L18.yu` | 4.4 | 122.8 | general | 0 → 4 |
| `spec/02-declarations__L150.yu` | 5.0 | 261.2 | general | 0 → 7 |
| `spec/02-declarations__L164.yu` | 12.3 | 245.0 | general | 0 → 8 |
| `spec/02-declarations__L88.yu` | 14.1 | 152.7 | general | 0 → 5 |
| `spec/02-declarations__L9.yu` | 8.5 | 201.0 | general | 0 → 5 |
| `spec/03c-control__L130.yu` | 26.5 | 182.3 | general | 0 → 4 |
| `spec/03c-control__L143.yu` | 151.1 | 179.3 | general | 4 → 4 |
| `spec/04-types__L218.yu` | 2.8 | 141.7 | general | 0 → 4 |
| `spec/06-roles__L488.yu` | 15.2 | 172.3 | general | 0 → 5 |
| `spec/09-parser-dsl__L8.yu` | 154.8 | 185.0 | general | 4 → 4 |
| `spec/traps__L96.yu` | 5.3 | 155.6 | general | 0 → 4 |
| `stripped__examples/03_for_last.yu` | 282.3 | 337.4 | general | 6 → 8 |
| `stripped__examples/06_undet_once.yu` | 327.6 | 413.8 | open | 4 → 5 |
| `stripped__examples/08_types.yu` | 27.7 | 168.9 | general | 1 → 7 |
| `stripped__examples/09_optional_record_args.yu` | 278.5 | 372.3 | open | 6 → 10 |
| `stripped__examples/11_attached_impl.yu` | 201.4 | 314.2 | general | 5 → 7 |
| `stripped__examples/13_console.yu` | 43.6 | 198.1 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 9.8 | 145.0 | general | 0 → 4 |
| `stripped__examples/realm-band-cache/render.yu` | 11.7 | 157.3 | general | 1 → 5 |
| `stripped__examples/state_handler_escape_repro.yu` | 262.0 | 288.9 | general | 5 → 5 |
| `stripped__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 318.7 | 403.2 | general | 8 → 11 |
| `stripped__tests_yulang_regressions_effect/record_spread_whole_public_signature.yu` | 153.9 | 189.8 | general | 5 → 5 |
| `stripped__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 218.9 | 250.5 | general | 5 → 7 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 402.2 | 538.0 | general | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 328.3 | 422.7 | general | 6 → 10 |
| `stripped__tests_yulang_regressions_runtime/result_api.yu` | 345.2 | 421.2 | general | 5 → 8 |
| `stripped__tests_yulang_regressions_runtime/result_propagation.yu` | 261.0 | 272.4 | general | 4 → 7 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 5.1 | 230.2 | general | 0 → 7 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.24秒。ビルドと通常 CLI の集計は別計上。
Linux x86_64、Core i7-12700、論理 CPU 19 に固定。Rust 1.100.1、`--release --features syntax`。
二つのプロセスに同一入力を交互に送り、先行する版を試行ごと、入力ごとに交替した。
各版各入力で準備1回、本計測3回。全試行で計測用バイナリの公開型またはエラーの位置と
原因を、同じ版の通常の最適化ビルドの CLI と照合した。

- `base_ns` と `candidate_ns` は各試行の `ordered + general + open + closed` の
  中央値。単位はナノ秒。`samples_ns` に3試行を順に記録した。
  `unreached` は空欄。起動、ファイル読込、標準 prelude の構築、実行、表示出力は除外した。
- `front` は構文解析・リンク・別名収集など、`ordered` は旧版の最初の経路と driver の準備、
  `general` は一般の経路（変更後は driver の準備を含む）、`open` は行を含むグラフの求解、`closed` は実行用の SCC の求解。
  後二つの時間は呼び出し元から引いた。制約生成と同時に行う命令生成、追加ライブラリの
  読込や名前解決の一部、公開型の投影は分離できず計測区間に含む。
  `link` は特殊化とその直後の処理、`display` は最終的な型表示。各区間は個別の中央値
  なので、加算した値と試行ごとの合計の中央値は一致しない場合がある。
- `calls` は front 以外の6区間の呼び出し回数。`constraints` は開いたグラフの
  require・flow・include・emit、閉じたグラフの edge・require の呼び出し数を順に記録。
  重複も含み、全種類の制約を網羅しない。各版の各入力で3回とも一致した。
- 増加した場合は、段階別中央値の増加が最大の区間を `largest_increase`、
  試行範囲の重なりを `overlap` に記録。`reason` は成否変更、診断変更、
  一般の経路への到達の変化（`entry_changed`）、残る区間の呼び出しや制約数の変化、
  計数値が同じ、の順に分類した。これだけで因果は特定できない。
- 旧版は546件で `ordered` に入り、うち514件で `general` にも入った。
  変更後は `ordered` が全件0回、`general` が546件で各1回。
  この比較は同一入力での実測であり、入力サイズに対する計算量の変化は扱わない。

## 再現

リポジトリ直下で実行する。計測用コードは新しい worktree にだけ追加し、ビルド後に取り除く。

```bash
set -eu
out=$(mktemp -d)
tool=tools/census/inference_time
python3 "$tool/build.py" "$out" dfde69286
for side in base candidate
do
    tree=$(mktemp -d)
    git worktree add --detach "$tree" "$(cat "$out/$side.commit")"
    (
        cd "$tree"
        export CARGO_TARGET_DIR="$out/build"
        cargo build --release --locked --offline -j3 -p yu-core --bin yulang --features syntax
        python3 tools/census/check_types_census.py "$out/$side-release" --migrated \
            --bin "$out/build/release/yulang"
    )
    git worktree remove "$tree"
done
python3 "$tool/measure.py" "$out" "$out/base-release" "$out/candidate-release" "$out/times.jsonl"
python3 "$tool/report.py" "$out/times.jsonl" "$out/timing.csv"
```
