# 構造体の Eq と辞書の前提推論を統合した時点の推論時間

2026-12-15 · `301c0cfdf` と `9a30c4766`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
入口統合直後の計測は `ff1e37594` の同じパスにある。

## 既存の成功と新たに表示できた型

通常 CLI の `check --types` で入力の相対パスとバイト列を照合した。
開発・最適化の両方で、基準版の `ok` 196件のうち194件は標準出力が一致した。
残りは出力が空だった Y2 診断用の2件。2026-12-15 の判断に従い、
`derive_unknown_via_field.yu` は `UnknownDeriveField`、
`derive_unsatisfied_field.yu` は `UnsatisfiedDerive` を期待した。
どちらも指定の診断に一致した。成功合計には含めず、CSV の
`expected_diagnostic` に原因を記録した。

`ok_ellipsis` 10件のうち8件、計10宣言の型全体の `…` が埋まった。
名前、順序、既知の型、改行は一致した。CSV の `improvements` に
行番号、名前、変更前と変更後の型を記録した。
前回の `6ee38a2b1` からは `derive_generic_field.yu` の
`same` に `point 'a -> point 'a -> bool where 'a: Eq` が付いた。
省略が残ったのは `assert_eq_generic_public_signature.yu` の原文と整形版。

| 指標 | 基準 | 開発 | 最適化 |
|---|---:|---:|---:|
| 全ての公開型を表示できた入力 | 196 | 225 | 229 |
| 省略の残る入力 | 10 | 2 | 2 |
| 成功合計 | 206 | 227 | 231 |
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
| ok → ok | 194 | 57.939 | 63.977 | 115 | 37 |
| ok → 期待した診断 | 2 | 0.281 | 0.420 | 2 | 1 |
| ok_ellipsis → ok | 8 | 2.189 | 2.655 | 7 | 1 |
| ok_ellipsis → ok_ellipsis | 2 | 0.329 | 0.326 | 1 | 0 |
| error → ok | 27 | 6.124 | 20.612 | 26 | 24 |
| error → error、区間に到達 | 313 | 64.680 | 87.675 | 198 | 99 |
| error → error、未到達 | 64 | — | — | — | — |

- 両版で公開型がすべて表示できた194件の合計は10.42%増。旧版で最初の経路だけで
  成功した22件は合計0.439 ms から4.788 ms になり、増加分の約72%を占めた。
  新しい入口は [標準の関数](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)と
  [利用側の式](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  にも制約を生成する。開いたグラフを4–14回解き、22件全てで試行範囲が離れた。
- 以前から一般の経路に進んだ172件は57.499 ms から59.189 ms。
  試行範囲が離れて増加した15件のうち14件は開いたグラフを解く回数が増えた。
  残る整形版の `str_method_local_binding.yu` は、開いた require が36から21に
  減り、flow と include が各1増えた。一般の処理で増えた時間の原因は特定できていない。
- 省略が消えた入力では、局所関数、パターン、値宣言に加え、生成した member の制約を解く。
  `listen` を含む例は flow が23から39、`total_amount` は57から91、
  パーサーパターンは16から23、`point::origin` は38から50、
  `derive_generic_field` は16から29に増えた。期待した診断の2件では新たに
  委譲先の存在や生成した比較の前提を検査する。
- 新規成功27件のうち24件はファイル操作を扱い、従来の拒否位置を通過して
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  に進む。残る3件は spec のレコード表示2件と型注釈1件である。失敗のままの入力でも
  診断が変わった場合は同量の仕事を比較できない。
- 中央値が増加しても試行範囲が重なった187件のうち86件は計数値が同じだった。
  3回の測定では小さな差を特定の変更に帰属できない。CSV はその場合も測定値を残す。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/06_undet_once.yu` | 315.0 | 470.5 | general | 4 → 5 |
| `main__examples/08_types.yu` | 22.3 | 219.9 | general | 1 → 7 |
| `main__examples/09_optional_record_args.yu` | 328.9 | 383.9 | open | 6 → 10 |
| `main__examples/12_cast.yu` | 199.8 | 244.0 | general | 4 → 9 |
| `main__examples/13_console.yu` | 56.8 | 188.0 | general | 0 → 6 |
| `main__examples/realm-band-cache/main.yu` | 24.0 | 290.4 | general | 1 → 12 |
| `main__examples/realm-band-cache/math/consts.yu` | 7.2 | 203.3 | general | 0 → 6 |
| `main__examples/realm-band-cache/render.yu` | 26.7 | 175.5 | general | 1 → 5 |
| `main__tests_yulang_regressions_diagnostics/derive_generic_field.yu` | 201.5 | 288.8 | general | 4 → 8 |
| `main__tests_yulang_regressions_diagnostics/derive_unsatisfied_field.yu` | 145.8 | 246.3 | general | 4 → 6 |
| `main__tests_yulang_regressions_runtime/list_first_last.yu` | 400.6 | 525.0 | general | 4 → 10 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.5 | 256.9 | general | 0 → 7 |
| `playground/yulang2-identity-island.yu` | 22.0 | 220.8 | general | 0 → 11 |
| `playground/yulang2-named-defaults.yu` | 305.2 | 409.3 | open | 5 → 11 |
| `playground/yulang2-ordinary-islands.yu` | 44.7 | 243.2 | general | 0 → 14 |
| `spec/01-lexical__L18.yu` | 6.3 | 150.5 | general | 0 → 4 |
| `spec/02-declarations__L150.yu` | 11.5 | 294.0 | general | 0 → 7 |
| `spec/02-declarations__L164.yu` | 12.8 | 324.2 | general | 0 → 9 |
| `spec/02-declarations__L88.yu` | 19.5 | 208.9 | general | 0 → 6 |
| `spec/02-declarations__L9.yu` | 13.9 | 246.7 | general | 0 → 7 |
| `spec/03c-control__L130.yu` | 39.1 | 233.6 | general | 0 → 4 |
| `spec/04-types__L218.yu` | 2.7 | 160.2 | general | 0 → 4 |
| `spec/06-roles__L488.yu` | 17.8 | 198.3 | general | 0 → 7 |
| `spec/traps__L96.yu` | 5.7 | 131.1 | general | 0 → 4 |
| `stripped__examples/03_for_last.yu` | 373.0 | 451.0 | general | 6 → 8 |
| `stripped__examples/06_undet_once.yu` | 338.5 | 487.0 | open | 4 → 5 |
| `stripped__examples/08_types.yu` | 34.3 | 267.6 | general | 1 → 7 |
| `stripped__examples/13_console.yu` | 39.1 | 196.2 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 11.7 | 172.3 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/render.yu` | 12.3 | 170.6 | general | 1 → 5 |
| `stripped__tests_yulang_regressions_runtime/error_display.yu` | 204.7 | 241.1 | general | 6 → 7 |
| `stripped__tests_yulang_regressions_runtime/list_first_last.yu` | 374.0 | 503.3 | general | 4 → 10 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 277.6 | 420.1 | open | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 292.0 | 373.7 | open | 6 → 10 |
| `stripped__tests_yulang_regressions_runtime/record_tail_spread_binds_whole.yu` | 184.1 | 244.7 | general | 5 → 6 |
| `stripped__tests_yulang_regressions_runtime/result_api.yu` | 340.3 | 412.9 | general | 5 → 8 |
| `stripped__tests_yulang_regressions_runtime/str_method_local_binding.yu` | 402.2 | 483.2 | general | 10 → 10 |
| `stripped__tests_yulang_regressions_runtime/tail_self_recursion_100000.yu` | 296.9 | 344.5 | general | 8 → 9 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 5.8 | 235.7 | general | 0 → 7 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.51秒。ビルドと通常 CLI の集計は別計上。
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
python3 "$tool/build.py" "$out" 9a30c4766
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
