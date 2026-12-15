# 構成子の合流と標準ライブラリの推論時間

2026-12-15 · `301c0cfdf` と `8f72de3bf`。[全610件の比較表](timing.csv)、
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

`ok_ellipsis` 10件で、計12宣言の型全体の `…` が埋まった。
名前、順序、すでに表示されていた型、改行は一致した。
CSV の `improvements` に行番号、名前、変更前と変更後の型を記録した。
前回の最適化版 `0f01b7145` と比べると、成功239件の公開型、成功・失敗の内訳、
省略の件数は変わらなかった。今回、新たに型が付いた標準ライブラリの
定義や制約生成の変化は [統合記録](integration.md) に示す。

| 指標 | 基準 | 開発 | 最適化 |
|---|---:|---:|---:|
| 全ての公開型を表示できた入力 | 196 | 235 | 239 |
| 省略の残る入力 | 10 | 0 | 0 |
| 成功合計 | 206 | 235 | 239 |
| runtime 原文のうち省略なし | 42 | 53 | 55 |
| examples 原文のうち省略なし | 20 | 21 | 21 |

仕様の加筆により現行の抽出器での `spec/05-effects.md` の行番号が変わった。
計測には基準版の worktree で両 CLI に対して抽出した同一の610件を使った。

開発版でのみ `file_text_with_nested_cross_file.yu` と
`file_text_with_nested_state_var.yu` の原文と整形版が構文エラーになった。
前回の開発版で [構文解析時のスタック使用量](../../../crates/yu-syntax/src/nesting.rs)
を記録すると、両原文とも深さ28で267,024バイトとなり、256 KiB の上限に達した。
プロセスのスタック上限を増やしてもパーサーの予算は変わらない。
今回この予算は変更していない。

## 区間ごとの変化

各入力の最適化ビルド3試行の中央値を合計した。

| 旧版 → 変更後 | 入力数 | 旧版 ms | 変更後 ms | 中央値が増加 | 試行範囲が重ならず増加 |
|---|---:|---:|---:|---:|---:|
| ok → ok | 194 | 54.870 | 51.219 | 56 | 32 |
| ok → 期待した診断 | 2 | 0.305 | 0.345 | 1 | 0 |
| ok_ellipsis → ok | 10 | 2.668 | 2.851 | 6 | 1 |
| error → ok | 35 | 7.327 | 22.302 | 29 | 26 |
| error → error、区間に到達 | 305 | 59.492 | 66.683 | 102 | 93 |
| error → error、未到達 | 64 | — | — | — | — |

- 両版で公開型をすべて表示できた194件の合計は6.65%減。
  試行ごとの合計は旧版 55.250–55.602 ms、変更後 52.019–52.298 ms。
  各入力で試行範囲が離れて短縮したもの69件、増加したもの32件、重なったもの93件。
- 旧版で最初の経路だけで成功した22件は 0.404 ms から 3.268 ms に増加。
  22件すべてで最大の増加区間は `general`。共通の driver と標準宣言の準備を
  含む区間で、変更後は計 3.001 ms。準備の内訳ごとの時間は未測定。
- 一般の経路まで進んでいた172件は 54.466 ms から 47.951 ms に減少した。
  [標準スキーム](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/library.rs)
  を同一プロセスで再利用する条件で、起動時間の比較を含まない。
  試行範囲が離れて増加した10件のうち、`06_undet_once` と `nondet_once_triple`
  では開いたグラフへの flow が16から64、include が16から36になった。
  省略可能なレコードの3件は既定値の依存関係を検査する `open` が増加し、
  flow は50から56になった。`result_api` の2件と `result_propagation` は
  標準関数の適用を含み、開いた求解はそれぞれ5回から9回、4回から7回になった。
  `showcase` は8回から12回、`list_first_last` は4回から6回になった。
- 省略が消えた10件で試行範囲が離れて増加したのは
  `assert_eq_generic_public_signature.yu` の原文。比較・表示と遅延引数の
  制約の処理を含み、flow は16から60になった。
- 新規成功35件はファイル操作24件、表明8件、spec のレコード表示と型注釈3件。
  以前の拒否位置より先のライブラリの読込、関数の検査、スキームの作成を含む。
- 両版で拒否され、試行範囲が離れて増加した93件はすべて `general` で増加が最大。
  48件は同じ診断までに開いた求解が1回（46件）または2回（2件）増えた。
  8件は旧版で簡易経路内の診断だった。残る37件は診断が変わった。
  どの群でも、計数値の差だけで個々の処理が占める時間は分離できない。
  全群のうち中央値が増えても試行範囲が重なった42件は原因を特定していない。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/06_undet_once.yu` | 311.3 | 396.0 | open | 4 → 1 |
| `main__examples/08_types.yu` | 26.5 | 147.5 | general | 1 → 3 |
| `main__examples/13_console.yu` | 55.0 | 134.6 | general | 0 → 2 |
| `main__examples/realm-band-cache/main.yu` | 33.4 | 301.3 | general | 1 → 8 |
| `main__examples/realm-band-cache/math/consts.yu` | 8.2 | 109.8 | general | 0 → 2 |
| `main__examples/realm-band-cache/render.yu` | 19.8 | 98.5 | general | 1 → 1 |
| `main__examples/showcase.yu` | 746.2 | 899.4 | general | 8 → 12 |
| `main__tests_yulang_regressions_effect/assert_eq_generic_public_signature.yu` | 170.0 | 186.9 | general | 4 → 2 |
| `main__tests_yulang_regressions_runtime/list_first_last.yu` | 391.3 | 615.8 | general | 4 → 6 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 328.3 | 372.8 | open | 4 → 1 |
| `main__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 262.3 | 324.6 | open | 6 → 6 |
| `main__tests_yulang_regressions_runtime/result_api.yu` | 434.5 | 537.7 | open | 5 → 9 |
| `main__tests_yulang_regressions_runtime/result_propagation.yu` | 263.8 | 423.3 | general | 4 → 7 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.0 | 251.5 | general | 0 → 3 |
| `playground/yulang2-identity-island.yu` | 21.2 | 140.4 | general | 0 → 7 |
| `playground/yulang2-ordinary-islands.yu` | 42.2 | 188.4 | general | 0 → 10 |
| `spec/01-lexical__L18.yu` | 3.8 | 70.6 | general | 0 → 0 |
| `spec/02-declarations__L150.yu` | 5.4 | 205.7 | general | 0 → 3 |
| `spec/02-declarations__L164.yu` | 12.2 | 238.3 | general | 0 → 5 |
| `spec/02-declarations__L88.yu` | 14.5 | 109.4 | general | 0 → 2 |
| `spec/02-declarations__L9.yu` | 8.4 | 105.5 | general | 0 → 3 |
| `spec/03c-control__L130.yu` | 26.5 | 106.0 | general | 0 → 0 |
| `spec/04-types__L218.yu` | 2.8 | 85.7 | general | 0 → 0 |
| `spec/06-roles__L488.yu` | 16.3 | 117.6 | general | 0 → 3 |
| `spec/traps__L96.yu` | 3.5 | 71.1 | general | 0 → 0 |
| `stripped__examples/08_types.yu` | 31.0 | 154.1 | general | 1 → 3 |
| `stripped__examples/09_optional_record_args.yu` | 308.2 | 375.0 | open | 6 → 6 |
| `stripped__examples/13_console.yu` | 39.4 | 142.2 | general | 0 → 2 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 10.9 | 106.5 | general | 0 → 2 |
| `stripped__examples/realm-band-cache/render.yu` | 13.7 | 128.3 | general | 1 → 1 |
| `stripped__tests_yulang_regressions_runtime/optional_record_defaults.yu` | 315.2 | 359.7 | open | 6 → 6 |
| `stripped__tests_yulang_regressions_runtime/result_api.yu` | 402.3 | 528.0 | open | 5 → 9 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 6.6 | 254.6 | general | 0 → 3 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.20秒。ビルドと通常 CLI の集計は別計上。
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
python3 "$tool/build.py" "$out" 8f72de3bf
frozen=$(mktemp -d)
git worktree add --detach "$frozen" 301c0cfdf
for side in base candidate
do
    tree=$(mktemp -d)
    git worktree add --detach "$tree" "$(cat "$out/$side.commit")"
    (
        cd "$tree"
        export CARGO_TARGET_DIR="$out/build"
        cargo build --release --locked --offline -j3 -p yu-core --bin yulang --features syntax
        python3 "$frozen/tools/census/check_types_census.py" "$out/$side-release" --migrated \
            --bin "$out/build/release/yulang"
    )
    git worktree remove "$tree"
done
git worktree remove "$frozen"
python3 "$tool/measure.py" "$out" "$out/base-release" "$out/candidate-release" "$out/times.jsonl"
python3 "$tool/report.py" "$out/times.jsonl" "$out/timing.csv"
```
