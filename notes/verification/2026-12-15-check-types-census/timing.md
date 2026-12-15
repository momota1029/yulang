# 値宣言のスキームとパーサーパターンを統合した時点の推論時間

2026-12-15 · `301c0cfdf` と `6ee38a2b1`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
入口統合直後の計測は `ff1e37594` の同じパスにある。

## 既存の成功と新たに表示できた型

通常 CLI の `check --types` で入力の相対パスとバイト列を照合した。
両ビルドで、基準版の `ok` 196件は標準出力が一致した。`ok_ellipsis` 10件のうち
3件は同一、7件は型全体の `…` が埋まった。名前、順序、既知の型、改行を保持した。
CSV の `improvements` に行番号、名前、変更前と変更後の型を記録した。
前回の `dfde69286` からは3入力、計5宣言の `…` が埋まった。2入力で `classify_parser_pattern` と `classify_parser_pattern_rest` が `str -> str`、1入力で `point::origin` が `point` になった。残る3入力は `derive_generic_field` と `assert_eq_generic_public_signature` の原文および後者の整形版。

| 指標 | 基準 | 開発 | 最適化 |
|---|---:|---:|---:|
| 全ての公開型を表示できた入力 | 196 | 226 | 230 |
| 省略の残る入力 | 10 | 3 | 3 |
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
| ok → ok | 196 | 50.668 | 58.184 | 137 | 48 |
| ok_ellipsis → ok | 7 | 1.831 | 2.381 | 6 | 4 |
| ok_ellipsis → ok_ellipsis | 3 | 0.484 | 0.503 | 2 | 0 |
| error → ok | 27 | 4.965 | 18.356 | 27 | 24 |
| error → error、区間に到達 | 313 | 55.973 | 80.009 | 221 | 108 |
| error → error、未到達 | 64 | — | — | — | — |

- 公開型をすべて表示できていた196件の合計は14.83%増。旧版で最初の経路だけで
  成功した22件は合計0.390 ms から4.222 ms になり、増加分の約51%を占めた。
  新しい入口は [標準の関数](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)と
  [利用側の式](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  にも制約を生成する。開いたグラフを4–14回解き、22件全てで試行範囲が離れた。
- 以前から一般の経路に進んだ174件は50.278 ms から53.962 ms。
  試行範囲が離れて増加した26件のうち21件は開いたグラフを解く回数が増えた。
  宣言に対する制約生成、公開スキームの保存も一般の処理に含まれる。
  残り5件のうち4件で制約数が変わり、`duration_units.yu` 原文は計数値が同じだった。
  この5件の時間差の原因は確定していない。
- 省略が消えた入力では、局所関数、パターン、値宣言の制約を解いている。
  `listen` を含む例は flow が23から39、`total_amount` は57から91、
  パーサーパターンは16から23、`point::origin` は38から50へ増えた。
- 新規成功27件のうち24件はファイル操作を扱い、従来の拒否位置を通過して
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  に進む。残る3件は spec のレコード表示2件と型注釈1件である。失敗のままの入力でも
  診断が変わった場合は同量の仕事を比較できない。
- 中央値が増加しても試行範囲が重なった209件のうち96件は計数値が同じだった。
  3回の測定では小さな差を特定の変更に帰属できない。CSV はその場合も測定値を残す。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/06_undet_once.yu` | 355.3 | 521.8 | general | 4 → 5 |
| `main__examples/08_types.yu` | 28.0 | 223.6 | general | 1 → 7 |
| `main__examples/09_optional_record_args.yu` | 348.9 | 458.5 | open | 6 → 10 |
| `main__examples/13_console.yu` | 58.2 | 187.0 | general | 0 → 6 |
| `main__examples/realm-band-cache/main.yu` | 23.6 | 286.6 | general | 1 → 12 |
| `main__examples/realm-band-cache/math/consts.yu` | 5.1 | 149.4 | general | 0 → 6 |
| `main__examples/realm-band-cache/render.yu` | 18.3 | 140.9 | general | 1 → 5 |
| `main__examples/showcase.yu` | 693.6 | 804.8 | general | 8 → 14 |
| `main__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 309.2 | 400.2 | general | 8 → 11 |
| `main__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 215.8 | 245.3 | general | 5 → 7 |
| `main__tests_yulang_regressions_runtime/duration_units.yu` | 472.1 | 508.8 | general | 4 → 4 |
| `main__tests_yulang_regressions_runtime/error_up_wrap.yu` | 198.6 | 232.7 | general | 4 → 4 |
| `main__tests_yulang_regressions_runtime/list_first_last.yu` | 375.0 | 498.2 | general | 4 → 10 |
| `main__tests_yulang_regressions_runtime/marked_force_for_no_ref_tail_65536.yu` | 169.9 | 184.2 | general | 4 → 5 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 307.9 | 411.7 | open | 4 → 5 |
| `main__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 260.6 | 379.7 | open | 6 → 10 |
| `main__tests_yulang_regressions_runtime/result_propagation.yu` | 259.1 | 326.3 | general | 4 → 7 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.0 | 264.6 | general | 0 → 7 |
| `migrated__tests_yulang_regressions_runtime/do_binding_state_protocol.yu` | 217.5 | 293.7 | general | 4 → 5 |
| `migrated__tests_yulang_regressions_runtime/file_mock_text_with_rollback_on_error.yu` | 316.6 | 390.0 | general | 6 → 7 |
| `playground/yulang2-button.yu` | 214.8 | 227.7 | general | 4 → 4 |
| `playground/yulang2-identity-island.yu` | 20.6 | 225.7 | general | 0 → 11 |
| `playground/yulang2-named-defaults.yu` | 264.3 | 372.1 | open | 5 → 11 |
| `playground/yulang2-ordinary-islands.yu` | 37.2 | 282.1 | general | 0 → 14 |
| `spec/01-lexical__L18.yu` | 4.2 | 121.4 | general | 0 → 4 |
| `spec/01-lexical__L33.yu` | 159.2 | 193.8 | general | 7 → 7 |
| `spec/02-declarations__L150.yu` | 5.0 | 223.1 | general | 0 → 7 |
| `spec/02-declarations__L164.yu` | 9.0 | 254.7 | general | 0 → 9 |
| `spec/02-declarations__L233.yu` | 224.9 | 285.5 | general | 7 → 8 |
| `spec/02-declarations__L88.yu` | 14.1 | 179.5 | general | 0 → 6 |
| `spec/02-declarations__L9.yu` | 8.4 | 154.2 | general | 0 → 7 |
| `spec/03c-control__L130.yu` | 27.1 | 171.2 | general | 0 → 4 |
| `spec/04-types__L218.yu` | 3.3 | 158.4 | general | 0 → 4 |
| `spec/06-roles__L349.yu` | 161.6 | 196.4 | general | 4 → 7 |
| `spec/06-roles__L488.yu` | 13.8 | 160.8 | general | 0 → 7 |
| `spec/traps__L96.yu` | 4.7 | 145.4 | general | 0 → 4 |
| `stripped__examples/03_for_last.yu` | 277.7 | 351.6 | general | 6 → 8 |
| `stripped__examples/06_undet_once.yu` | 285.8 | 409.0 | open | 4 → 5 |
| `stripped__examples/08_types.yu` | 29.4 | 180.8 | general | 1 → 7 |
| `stripped__examples/09_optional_record_args.yu` | 247.2 | 399.1 | general | 6 → 10 |
| `stripped__examples/10_effect_handler.yu` | 273.1 | 350.2 | general | 6 → 8 |
| `stripped__examples/13_console.yu` | 53.2 | 179.0 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 9.5 | 146.6 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/render.yu` | 10.0 | 149.8 | general | 1 → 5 |
| `stripped__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 339.8 | 436.6 | general | 8 → 11 |
| `stripped__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 199.8 | 258.1 | general | 5 → 7 |
| `stripped__tests_yulang_regressions_runtime/clock_mock_now_handler.yu` | 383.5 | 475.5 | general | 6 → 8 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 260.4 | 431.4 | general | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 295.8 | 345.8 | open | 6 → 10 |
| `stripped__tests_yulang_regressions_runtime/record_field_named_like_str_method.yu` | 261.2 | 279.8 | general | 6 → 8 |
| `stripped__tests_yulang_regressions_runtime/str_method_local_binding.yu` | 365.2 | 390.1 | general | 10 → 10 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 4.7 | 237.5 | general | 0 → 7 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.14秒。ビルドと通常 CLI の集計は別計上。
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
  読込や名前解決の一部、公開スキームの保存を含む。
  `link` は特殊化とその直後の処理、`display` は両版とも `exports::finish` の実行時間。新しい版では最終的な型表示と `Script::schemes` の配列への格納を含む。各区間は個別の中央値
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
python3 "$tool/build.py" "$out" 6ee38a2b1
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
