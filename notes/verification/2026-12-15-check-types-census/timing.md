# 局所宣言と積の注釈を共通の制約で検査した時点の推論時間

2026-12-15 · `301c0cfdf` と `ad55f12b6`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
入口統合直後の計測は `ff1e37594` の同じパスにある。

## 既存の成功と新たに表示できた型

通常 CLI の `check --types` で入力の相対パスとバイト列を照合した。
両ビルドで、基準版の `ok` 196件は標準出力が一致した。`ok_ellipsis` 10件のうち
6件は同一、4件は型全体の `…` が埋まった。名前、順序、既知の型、改行を保持した。
2026-12-15 のユーザー決定に基づき、この変更だけを許し、CSV の `improvements` に
行番号、名前、変更前と変更後の型を記録した。テストの既存の期待値は変更していない。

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
| ok → ok | 196 | 58.769 | 62.938 | 111 | 30 |
| ok_ellipsis → ok | 4 | 1.411 | 1.631 | 3 | 3 |
| ok_ellipsis → ok_ellipsis | 6 | 1.156 | 1.316 | 3 | 0 |
| error → ok | 27 | 6.588 | 21.739 | 26 | 24 |
| error → error、区間に到達 | 313 | 65.884 | 87.273 | 195 | 95 |
| error → error、未到達 | 64 | — | — | — | — |

- 既存成功196件で合計7.09%増。このうち旧版で最初の経路だけで成功した22件は
  合計0.472 ms から4.398 ms になり、全増加分の約94%を占めた。新しい入口は
  [標準の関数](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)と
  [利用側の式](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  にも制約を生成する。開いた求解が0–1回から4–13回に増え、22件全てで試行範囲が離れた。
- 以前から一般の経路に進んだ174件は58.297 ms から58.540 ms。試行範囲が離れて
  増加した8件のうち7件で開いた求解が増えた。残る整形版の
  `error_auto_up_annotation.yu` は閉じた require が21から12に減っても一般の処理が増えた。
  この内訳は分離できなかった。
- 省略が消えた2例は原文と整形版の両方で追加の制約を解く。
  `listen` を含む例は flow が23から39、include が20から40に増えた。
  `total_amount` を含む例は flow が57から91、include が58から99に増えた。
- 新規成功27件のうち24件はファイル操作を扱い、従来の拒否位置を通過して
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  に進む。残る3件は spec のレコード表示2件と型注釈1件である。失敗のままの入力でも
  診断が変わった場合は同量の仕事を比較できない。
- 中央値が増加しても試行範囲が重なった186件のうち93件は計数値が同じだった。
  3回の測定では小さな差を特定の変更に帰属できない。CSV はその場合も測定値を残す。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/08_types.yu` | 22.0 | 190.6 | general | 1 → 7 |
| `main__examples/10_effect_handler.yu` | 284.4 | 375.2 | general | 6 → 8 |
| `main__examples/13_console.yu` | 55.7 | 168.7 | general | 0 → 6 |
| `main__examples/realm-band-cache/main.yu` | 27.5 | 298.7 | general | 1 → 9 |
| `main__examples/realm-band-cache/math/consts.yu` | 5.2 | 155.5 | general | 0 → 4 |
| `main__examples/realm-band-cache/render.yu` | 21.9 | 144.0 | general | 1 → 5 |
| `main__tests_yulang_regressions_diagnostics/top_level_mutable_binding.yu` | 169.7 | 212.5 | general | 4 → 5 |
| `main__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 338.8 | 433.5 | general | 8 → 11 |
| `main__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 244.2 | 272.6 | general | 5 → 7 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 385.9 | 464.5 | open | 4 → 5 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 5.4 | 252.9 | general | 0 → 7 |
| `playground/yulang2-identity-island.yu` | 24.8 | 233.6 | general | 0 → 11 |
| `playground/yulang2-ordinary-islands.yu` | 63.2 | 267.0 | general | 0 → 13 |
| `spec/01-lexical__L18.yu` | 6.9 | 190.1 | general | 0 → 4 |
| `spec/02-declarations__L150.yu` | 7.8 | 238.2 | general | 0 → 7 |
| `spec/02-declarations__L164.yu` | 12.5 | 254.5 | general | 0 → 8 |
| `spec/02-declarations__L88.yu` | 17.7 | 164.4 | general | 0 → 5 |
| `spec/02-declarations__L9.yu` | 9.3 | 168.1 | general | 0 → 5 |
| `spec/03c-control__L130.yu` | 31.1 | 186.0 | general | 0 → 4 |
| `spec/04-types__L218.yu` | 3.1 | 151.7 | general | 0 → 4 |
| `spec/06-roles__L488.yu` | 23.2 | 187.9 | general | 0 → 5 |
| `spec/traps__L96.yu` | 6.4 | 152.0 | general | 0 → 4 |
| `stripped__examples/06_undet_once.yu` | 412.5 | 478.8 | open | 4 → 5 |
| `stripped__examples/08_types.yu` | 44.2 | 259.2 | general | 1 → 7 |
| `stripped__examples/11_attached_impl.yu` | 242.4 | 370.7 | general | 5 → 7 |
| `stripped__examples/13_console.yu` | 54.3 | 198.6 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 10.8 | 140.1 | general | 0 → 4 |
| `stripped__examples/realm-band-cache/render.yu` | 12.9 | 159.9 | general | 1 → 5 |
| `stripped__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 374.0 | 421.6 | general | 8 → 11 |
| `stripped__tests_yulang_regressions_runtime/error_auto_up_annotation.yu` | 300.0 | 395.5 | general | 4 → 4 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 305.6 | 481.8 | general | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/result_api.yu` | 340.1 | 429.7 | general | 5 → 8 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 6.3 | 235.9 | general | 0 → 7 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.43秒。ビルドと通常 CLI の集計は別計上。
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
python3 "$tool/build.py" "$out" ad55f12b6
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
