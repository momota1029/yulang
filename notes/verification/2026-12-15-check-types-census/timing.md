# 標準スキームの再利用、多相再帰と引数変換の統合時の推論時間

2026-12-15 · `301c0cfdf` と `5b4d64b1d`。[全610件の比較表](timing.csv)、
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
前回の `9a30c4766` とも照合し、開発・最適化とも610件の成否と標準出力が一致した。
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
| ok → ok | 194 | 51.884 | 47.403 | 51 | 25 |
| ok → 期待した診断 | 2 | 0.322 | 0.303 | 1 | 0 |
| ok_ellipsis → ok | 8 | 2.166 | 2.124 | 4 | 2 |
| ok_ellipsis → ok_ellipsis | 2 | 0.320 | 0.205 | 0 | 0 |
| error → ok | 27 | 5.307 | 17.782 | 25 | 24 |
| error → error、区間に到達 | 313 | 58.532 | 62.767 | 100 | 92 |
| error → error、未到達 | 64 | — | — | — | — |

- 両版で公開型をすべて表示できた194件の合計は8.64%減。試行ごとに同じ194件を
  合計すると旧版は 51.568–53.065 ms、変更後は 46.931–47.901 ms だった。
  試行範囲が離れて短縮したもの104件、増加したもの25件、重なったもの65件。
- 旧版で最初の経路だけで成功した22件は 0.371 ms から 2.942 ms に増加した。
  22件すべてで最大の増加区間は `general`。ここには共通の driver と標準宣言の
  準備も含む。変更後のこの区間だけで計 2.708 ms を使った。開いた求解を
  一度も呼ばない入力にもこの費用がかかる。内訳ごとの時間は未測定。
- 旧版で一般の経路にも進んだ172件は 51.513 ms から 44.461 ms に減少した。
  [標準関数のスキーム](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/library.rs)
  を再利用するため、前回の `9a30c4766` と比べると194件中193件で開いた求解が
  4回ずつ減った。残る `spec/04-types__L45.yu` では完全な注釈の検査が1回増え、
  差し引き3回減った。各計測プロセス内で同じ prelude を使うため、これは再利用時の結果である。
  毎回プロセスを起動する場合の短縮は確認していない。
- 172件中、範囲が離れて遅くなった3件はいずれも `open` で増加が最大だった。
  `nondet_once_triple.yu` の原文と整形版は `each`、`guard` と演算を含む
  初期化式を同じグラフで扱い、flow が16から76、include が16から36に増えた。
  `yulang2-named-defaults.yu` は省略可能な field と3つの適用を検査し、
  開いた求解が5から7、flow が32から43に増えた。
- 省略が消えた8件で範囲が離れて遅くなったのは、生成した `Eq` の前提を解く
  `derive_generic_field.yu` と、局所 handler の `total_amount` を推論する
  `nested_handler_contract_public_signatures.yu`。後者では flow が57から75、
  include が58から85に増えた。
- 新規成功27件のうち24件はファイル操作を扱い、以前の拒否位置から先の
  [ライブラリの読込と関数の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  に進む。残る3件は spec のレコード表示2件と型注釈1件。
- 両版で拒否され、範囲が離れて遅くなった92件はすべて `general` で増加が最大。
  48件はファイル操作と設定の読込で同じ診断までに開いた求解が1–2回増えた。
  8件は旧版で簡易経路内の診断だった。残る36件は診断が変わり、同じ仕事量での
  比較はできない。中央値が増えても試行範囲が重なった全38件は、原因を特定していない。

既存の成功で試行範囲が重ならず時間が増えた入力を示す。

| 入力 | 旧版 µs | 変更後 µs | 最大増加区間 | 開いた求解回数 |
|---|---:|---:|---|---:|
| `main__examples/08_types.yu` | 27.5 | 159.7 | general | 1 → 3 |
| `main__examples/13_console.yu` | 48.5 | 104.1 | general | 0 → 2 |
| `main__examples/realm-band-cache/main.yu` | 22.6 | 281.5 | general | 1 → 8 |
| `main__examples/realm-band-cache/math/consts.yu` | 5.1 | 99.5 | general | 0 → 2 |
| `main__examples/realm-band-cache/render.yu` | 17.1 | 96.8 | general | 1 → 1 |
| `main__tests_yulang_regressions_diagnostics/derive_generic_field.yu` | 181.5 | 230.5 | general | 4 → 4 |
| `main__tests_yulang_regressions_effect/nested_handler_contract_public_signatures.yu` | 333.6 | 396.8 | general | 8 → 7 |
| `main__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 332.2 | 383.0 | open | 4 → 1 |
| `main__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 3.2 | 207.4 | general | 0 → 3 |
| `playground/yulang2-identity-island.yu` | 25.2 | 146.4 | general | 0 → 7 |
| `playground/yulang2-named-defaults.yu` | 272.5 | 332.0 | open | 5 → 7 |
| `playground/yulang2-ordinary-islands.yu` | 37.9 | 186.1 | general | 0 → 10 |
| `spec/01-lexical__L18.yu` | 5.0 | 75.9 | general | 0 → 0 |
| `spec/02-declarations__L150.yu` | 5.6 | 189.9 | general | 0 → 3 |
| `spec/02-declarations__L164.yu` | 12.6 | 198.6 | general | 0 → 5 |
| `spec/02-declarations__L88.yu` | 13.7 | 113.2 | general | 0 → 2 |
| `spec/02-declarations__L9.yu` | 8.5 | 104.0 | general | 0 → 3 |
| `spec/03c-control__L130.yu` | 25.8 | 95.7 | general | 0 → 0 |
| `spec/04-types__L218.yu` | 2.5 | 70.8 | general | 0 → 0 |
| `spec/06-roles__L488.yu` | 13.4 | 113.0 | general | 0 → 3 |
| `spec/traps__L96.yu` | 3.6 | 70.0 | general | 0 → 0 |
| `stripped__examples/08_types.yu` | 30.0 | 135.8 | general | 1 → 3 |
| `stripped__examples/13_console.yu` | 37.5 | 122.4 | general | 0 → 2 |
| `stripped__examples/realm-band-cache/math/consts.yu` | 8.8 | 90.5 | general | 0 → 2 |
| `stripped__examples/realm-band-cache/render.yu` | 9.9 | 99.6 | general | 1 → 1 |
| `stripped__tests_yulang_regressions_runtime/nondet_once_triple.yu` | 297.7 | 419.8 | open | 4 → 1 |
| `stripped__tests_yulang_regressions_runtime/test_runner_captured_output.yu` | 7.0 | 180.6 | general | 0 → 3 |

## 計測区間と CSV の読み方

前回ビルドした `301c0cfdf` のプローブと CLI 集計を再利用し、両版を今回の同じ組で再計測した。
計測プロセスは2個、入力を比較した区間は2.07秒。ビルドと通常 CLI の集計は別計上。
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
python3 "$tool/build.py" "$out" 5b4d64b1d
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
