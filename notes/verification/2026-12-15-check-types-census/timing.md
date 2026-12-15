# スクリプトの入口を統合した時点での推論時間

2026-12-15 · `301c0cfdf` と `9db309734`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
比較対象は入口を統一した直後。入れ子の値の表示を変更した `8e0699f58` でも
通常 CLI の集計をやり直し、開発・最適化の両方で全610件の成否と公開型出力が
`9db309734` と一致した。時間は再測定していない。統合前の測定は `34649e57f` にある。

## 同じ入力を比較した結果

両版の通常の `yulang check --types` で相対パスと入力バイト列を照合した。
既存の成功196件と型表示に省略のある10件は状態と公開型出力が一致した。
開発ビルドでは成功が196件から217件、うち runtime の原文は42件から51件、
examples の原文は20件のまま。最適化ビルドでは成功が196件から221件になった。
`file_text_with_nested_cross_file.yu` と `file_text_with_nested_state_var.yu`
の原文と整形版は開発ビルドで構文エラーになる。
[構文解析の上限](../../../crates/yu-syntax/src/nesting.rs)はスタック消費量で決まる。
この4件のビルド間の差は原因を確定していない。

両版の最適化ビルドで各入力の3試行の中央値を合計した。

| 旧版 → 変更後 | 入力数 | 旧版 ms | 変更後 ms | 中央値が増加 | 試行範囲が重ならず増加 |
|---|---:|---:|---:|---:|---:|
| ok → ok | 196 | 54.821 | 60.756 | 121 | 34 |
| ok_ellipsis → ok_ellipsis | 10 | 2.494 | 2.502 | 5 | 1 |
| error → ok | 25 | 5.366 | 19.009 | 25 | 24 |
| error → error、区間に到達 | 315 | 60.641 | 83.681 | 208 | 94 |
| error → error、未到達 | 64 | — | — | — | — |

## 時間が増えた箇所

既存成功196件の合計は約10.83%増。各入力は独立に計測した。
下の二群は旧版が一般の経路まで進んだかで区別した。

- 旧版で最初の経路だけで成功した22件は合計0.410 ms から4.266 ms になり、
  増加分の約65%を占める。21件で試行範囲が重ならない。この群は開いた求解が
  0–1回から4–13回に増えた。新しい入口は [標準の関数](../../../crates/yu-core/src/effect/nominal/syntax/script/bindings.rs)
  と [利用側の式](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  にも制約を生成する。一般の処理の合計は3.717 ms。短いファイルでの固定費が課題である。
- 以前から一般の経路に進んだ174件は合計54.410 ms から56.490 ms。
  試行範囲が重ならず増加した13件中12件は開いた求解の回数が増えた。
  `for_ref_tail_known_state_4096.yu` の原文は測った制約数と求解回数が同じで、
  一般の処理の内訳までは切り分けられなかった。型表示に省略のある
  `nested_handler_contract_public_signatures.yu` の原文は flow が57から69、
  include が58から68に増えた。
- 新規成功25件中24件はファイル操作の実装により従来の拒否位置を通過し、
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  が増えた。例えば `file_text_with_nested_cross_file.yu` は閉じた辺が0本から204本に増えた。
  残りの `spec/04-types__L53.yu` は式の `as list int` を処理し、閉じた検査に達した。
- 両版で拒否し、試行範囲が重ならず増加した94件のうち32件は最初の診断が変わり、
  10件は新たに一般の経路に進み、50件は求解回数か制約数が変化した。
  `subtype_tuple_nested.yu` と `spec/01-lexical__L67.yu` の2件は計数値が同じ。
  計数値が同じ場合や試行が重なる場合に、個別の遅延の原因までは確定できない。

既存成功で試行範囲が重ならず増加した全件を示す。
`general` には旧版の `ordered` に含まれた準備も移ったため、区間の増加だけで
ファイル全体の差は説明できない。

| 入力 | 旧版 µs | 変更後 µs | 増加最大の区間 | 開いた求解の回数 |
|---|---:|---:|---|---|
| `main__examples/06_undet_once.yu` | 349.9 | 483.7 | general | 4 → 5 |
| `main__examples/08_types.yu` | 24.8 | 204.5 | general | 1 → 7 |
| `main__examples/13_console.yu` | 56.5 | 182.7 | general | 0 → 6 |
| `main__examples/realm-band-cache/main.yu` | 26.0 | 368.6 | general | 1 → 9 |
| `main__examples/realm-band-cache/math/consts.yu` | 5.3 | 164.6 | general | 0 → 4 |
| `main__examples/realm-band-cache/render.yu` | 25.6 | 177.1 | general | 1 → 5 |
| `main__tests_yulang_regressions_runtime/for_ref_tail_known_state_4096.yu` | 194.0 | 263.6 | general | 4 → 4 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 364.1 | 506.2 | general | 4 → 5 |
| `main__tests_yulang_regressions_runtime/result_propagation.yu` | 237.0 | 313.8 | general | 4 → 7 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.2 | 230.0 | general | 0 → 7 |
| `migrated__tests_yulang_regressions_runtime/do_binding_state_protocol.yu` | 274.3 | 316.8 | general | 4 → 5 |
| `playground/yulang2-identity-island.yu` | 27.3 | 232.5 | general | 0 → 11 |
| `playground/yulang2-ordinary-islands.yu` | 39.5 | 257.2 | general | 0 → 13 |
| `spec/01-lexical__L18.yu` | 5.0 | 132.9 | general | 0 → 4 |
| `spec/02-declarations__L150.yu` | 5.5 | 235.4 | general | 0 → 7 |
| `spec/02-declarations__L164.yu` | 10.6 | 240.8 | general | 0 → 8 |
| `spec/02-declarations__L88.yu` | 16.1 | 172.0 | general | 0 → 5 |
| `spec/02-declarations__L9.yu` | 8.8 | 158.5 | general | 0 → 5 |
| `spec/04-types__L218.yu` | 3.3 | 153.9 | general | 0 → 4 |
| `spec/05-effects__L362.yu` | 235.3 | 249.3 | general | 4 → 5 |
| `spec/05-effects__L380.yu` | 225.9 | 246.4 | general | 4 → 5 |
| `spec/06-roles__L488.yu` | 14.8 | 160.9 | general | 0 → 5 |
| `spec/traps__L96.yu` | 5.1 | 123.2 | general | 0 → 4 |
| `stripped__examples/06_undet_once.yu` | 288.1 | 431.3 | general | 4 → 5 |
| `stripped__examples/08_types.yu` | 30.7 | 187.3 | general | 1 → 7 |
| `stripped__examples/11_attached_impl.yu` | 195.5 | 261.4 | general | 5 → 7 |
| `stripped__examples/13_console.yu` | 47.3 | 200.0 | general | 0 → 6 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 9.8 | 151.9 | general | 0 → 4 |
| `stripped__examples/realm-band-cache/render.yu` | 11.1 | 146.1 | general | 1 → 5 |
| `stripped__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 198.2 | 243.3 | general | 5 → 7 |
| `stripped__tests_yulang_regressions_runtime/clock_mock_now_handler.yu` | 396.2 | 491.9 | general | 6 → 8 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 300.6 | 404.8 | open | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/record_tail_spread_binds_whole.yu` | 186.2 | 275.7 | general | 5 → 6 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 5.1 | 215.2 | general | 0 → 7 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.31秒。ビルドと通常 CLI の集計は別計上。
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
python3 "$tool/build.py" "$out" 9db309734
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
