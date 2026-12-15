# 宣言の順序・式の制約・単項 role を統合した時点での推論時間

2026-12-15 · `301c0cfdf` と `48c6e529b`。[全610件の比較表](timing.csv)、
[計測コード](../../../tools/census/inference_time/)、[検証範囲](integration.md)。
通常の CLI は両版とも二つの入口を持つ。旧測定は `5529040f0` にある。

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
| ok → ok | 196 | 51.092 | 52.609 | 116 | 18 |
| ok_ellipsis → ok_ellipsis | 10 | 2.308 | 2.390 | 6 | 0 |
| error → ok | 25 | 4.799 | 17.684 | 25 | 24 |
| error → error、区間に到達 | 315 | 55.249 | 71.566 | 217 | 89 |
| error → error、未到達 | 64 | — | — | — | — |

## 時間が増えた箇所

- 既存成功196件の合計は約2.97%増。一般の処理は38.029 ms から39.172 ms、
  開いた制約の求解は4.464 ms から5.298 ms、閉じた求解は1.688 ms から1.224 ms。
  試行範囲が重ならず遅くなった18件中16件は開いた求解が増えた。
  [式の制約生成](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source.rs)
  を呼び出し記法によらず行うようにしたため、従来検査を省略していた式でも
  グラフを構築して解く。特に `06_undet_once.yu` と `nondet_once_triple.yu`
  は求解が4回から5回になり、求解そのものの時間の増加が最も大きい。
- `str_method_local_binding.yu` の整形版は求解回数が同じで、開いたグラフの
  flow と include が各1回増え、require は15回減った。`07-display__L159.yu`
  は計数値が全て同じ。この2件で増加が最大の区間は宣言位置の登録や
  スキームの具体化を含む一般の処理。区間内の原因は切り分けていない。
  試行範囲が重なる増加についても個別の遅延の原因は確定できない。
- 新規成功25件のうち24件はファイル操作の実装により従来の拒否位置を通過し、
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  が増えた。例えば `file_text_with_nested_cross_file.yu` は閉じた辺が0本から204本に増えた。
  残りの `spec/04-types__L53.yu` は式の `as list int` を処理できるようになり、
  閉じた検査まで到達した。両版で拒否した入力にも、最初の診断が異なるため
  同じ量の処理を比較できないものがある。CSV の `reason` と各区間の時間を参照。

既存成功で試行範囲が重ならず増加した全件を示す。

| 入力 | 旧版 µs | 変更後 µs | 増加最大の区間 | 開いた求解の回数 |
|---|---:|---:|---|---|
| `main__examples/06_undet_once.yu` | 314.7 | 474.0 | open | 4 → 5 |
| `main__examples/09_optional_record_args.yu` | 299.6 | 335.9 | open | 6 → 10 |
| `main__examples/clock_effect_direct_repro.yu` | 810.7 | 840.0 | general | 6 → 7 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 296.7 | 414.6 | open | 4 → 5 |
| `main__tests_yulang_regressions_runtime/result_api.yu` | 330.1 | 416.0 | general | 5 → 8 |
| `migrated__tests_yulang_regressions_runtime/file_mock_text_with_rollback_on_error.yu` | 327.6 | 361.6 | general | 6 → 7 |
| `playground/yulang2-named-defaults.yu` | 252.5 | 316.1 | open | 5 → 11 |
| `spec/05-effects__L362.yu` | 196.8 | 235.0 | general | 4 → 5 |
| `spec/07-display__L159.yu` | 181.8 | 198.0 | general | 6 → 6 |
| `stripped__examples/06_undet_once.yu` | 304.9 | 402.2 | open | 4 → 5 |
| `stripped__examples/11_attached_impl.yu` | 188.5 | 247.0 | general | 5 → 7 |
| `stripped__tests_yulang_regressions_runtime/attached_impl_pick.yu` | 209.4 | 260.0 | general | 5 → 7 |
| `stripped__tests_yulang_regressions_runtime/clock_mock_now_handler.yu` | 384.7 | 414.6 | general | 6 → 8 |
| `stripped__tests_yulang_regressions_runtime/clock_now_unsupported_host.yu` | 263.1 | 291.0 | general | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 301.6 | 422.7 | open | 4 → 5 |
| `stripped__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 277.7 | 313.5 | open | 6 → 10 |
| `stripped__tests_yulang_regressions_runtime/result_api.yu` | 344.7 | 445.8 | general | 5 → 8 |
| `stripped__tests_yulang_regressions_runtime/str_method_local_binding.yu` | 422.1 | 463.7 | general | 10 → 10 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.04秒。ビルドと通常 CLI の集計は別計上。
Linux x86_64、Core i7-12700、論理 CPU 19 に固定。Rust 1.100.1、`--release --features syntax`。
二つのプロセスに同一入力を交互に送り、先行する版を試行ごと、入力ごとに交替した。
各版各入力で準備1回、本計測3回。全試行で計測用バイナリの公開型またはエラーの位置と
原因を、同じ版の通常の最適化ビルドの CLI と照合した。

- `base_ns` と `candidate_ns` は各試行の `ordered + general + open + closed` の
  中央値。単位はナノ秒。`samples_ns` に3試行を順に記録した。
  `unreached` は空欄。起動、ファイル読込、標準 prelude の構築、実行、表示出力は除外した。
- `front` は構文解析・リンク・別名収集など、`ordered` は最初の経路と driver の準備、
  `general` は一般の経路、`open` は行を含むグラフの求解、`closed` は実行用の SCC の求解。
  後二つの時間は呼び出し元から引いた。制約生成と同時に行う命令生成、追加ライブラリの
  読込や名前解決の一部、公開型の投影は分離できず計測区間に含む。
  `link` は特殊化とその直後の処理、`display` は最終的な型表示。各区間は個別の中央値
  なので、加算した値と試行ごとの合計の中央値は一致しない場合がある。
- `calls` は front 以外の6区間の呼び出し回数。`constraints` は開いたグラフの
  require・flow・include・emit、閉じたグラフの edge・require の呼び出し数を順に記録。
  重複も含み、全種類の制約を網羅しない。各版の各入力で3回とも一致した。
- 増加した場合は、段階別中央値の増加が最大の区間を `largest_increase`、
  試行範囲の重なりを `overlap` に記録。`reason` は成否変更、診断変更、
  計数した処理量の変化、計数値が同じ、の順に分類した。これだけで因果は特定できない。
- 両版とも546件が最初の経路に入り、うち514件が一般の経路にも入った。
  このため今回の表は二つの経路を統合する前の比較として残す。

## 再現

リポジトリ直下で実行する。計測用コードは新しい worktree にだけ追加し、ビルド後に取り除く。

```bash
set -eu
out=$(mktemp -d)
tool=tools/census/inference_time
python3 "$tool/build.py" "$out" 48c6e529b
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
