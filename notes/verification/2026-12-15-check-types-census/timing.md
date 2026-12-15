# 部分適用と境界伝播を変更した時点での推論時間

2026-12-15 · `301c0cfdf` と `367c4c240`。後者も二つの入口を持つ中間版である。
[全610件の比較表](timing.csv)と[計測用のコード](../../../tools/census/inference_time/)。

## 同じ入力を比較した結果

両版の通常の `yulang check --types` で相対パスと入力バイト列を照合した。
従来の開発ビルドで `ok` は196件から216件、うち runtime は42件から51件、
examples は20件のまま。旧版で通った全件の公開型出力と、別計上の
`ok_ellipsis` 10件の状態と出力が一致した。

速度は両版とも最適化したビルドで比較した。各入力の3試行の中央値を合計した値を示す。
構文解析などで両方とも計測区間に入らなかった64件は最後の行に分けた。

| 旧版 → 変更後 | 入力数 | 旧版 ms | 変更後 ms | 中央値が増加 | 3試行の範囲が重ならず増加 |
|---|---:|---:|---:|---:|---:|
| ok → ok | 196 | 52.294 | 52.472 | 104 | 10 |
| ok_ellipsis → ok_ellipsis | 10 | 2.409 | 2.486 | 7 | 1 |
| error → ok | 24 | 4.902 | 18.202 | 24 | 24 |
| error → error、区間に到達 | 316 | 57.734 | 73.816 | 194 | 81 |
| error → error、未到達 | 64 | — | — | — | — |

最適化時も既存の全成功例の出力は一致。成功は196件から220件になった。
`file_text_with_nested_cross_file.yu` と `file_text_with_nested_state_var.yu`
の原文と整形版の4件は、開発ビルドでは構文エラーになる。
[構文解析の上限](../../../crates/yu-syntax/src/nesting.rs)はネイティブのスタック消費量で
決まる。ビルド間で診断が異なる原因の切り分けは未完了。最初に開発ビルドの期待結果と
最適化したプローブを照合した2回の試行は不一致で中断し、表に含めていない。部分適用の括弧と入れ子に対応する前の `511ca88af` でも
同一条件で1組を計測した。既存成功196件の合計は49.512 ms から49.659 ms。
下表と CSV は変更後に両版を改めて計測した結果である。

## 時間が増えた箇所

- 既存の成功196件で合計は約0.34%増。実行用の閉じた求解の中央値の合計は
  1.686 ms から1.291 ms になった。全体の高速化を示す結果ではない。
  196件のうち試行範囲が重ならず遅かった10件を下表に示す。
- 新規成功24件と、最初の診断が変わった32件はすべてファイル操作に関係する。
  いずれも一般のスクリプト処理の増加が最大だった。
  [file の読込と関数群の推論](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
  が加わり、以前の未対応箇所を通過して後続の検査へ進む。
  例えば `file_text_with_nested_cross_file.yu` は閉じた求解まで到達し、値の辺が
  16本から60本、閉じた辺が0本から204本になった。
- 同じ診断でも `config_load_native.yu` では `{{file}}` が
  [file の読込条件](../../../crates/yu-core/src/effect/nominal/syntax/surface.rs)に入り、
  `load` が見つからないと分かるまでに開いたグラフの求解が4回から9回に増えた。
  `file_native_meta_file.yu` では求解の回数は同じでも、名前の解決に失敗する前に
  file と依存モジュールを準備する。標準ライブラリを宣言解決前に読む費用が残る。
- 増加329件のうち213件は試行範囲が重なった。3回で原因や統計的な有意差は断定できない。
  件数が同じで範囲が重ならない28件のうち、27件で一般のスクリプト処理が最大の増加区間。
  個々の関数への帰属は未確認である。

| 既存の成功入力 | 増加 µs | 観察した差 |
|---|---:|---|
| stripped / 03_for_last | 116.3 | 値の辺が37→49、行の辺が37→47 |
| stripped / instant_duration_core | 67.3 | 上界の要求は17→14。一般のスクリプト処理で増加、詳細は未特定 |
| stripped / clock_now_unsupported_host | 66.0 | 制約数が同じで一般のスクリプト処理が増加、詳細は未特定 |
| migrated / file_mock_text_with_rollback_on_error | 51.6 | 値の辺が37→49、行の辺が37→47 |
| main / instant_duration_debug | 43.2 | 上界の要求は15→13。一般のスクリプト処理で増加、詳細は未特定 |
| main / result_api | 37.6 | 値の辺が23→42、行の辺が24→38。開いた求解が約24 µs 増加 |
| spec / 03c-control L116 | 32.7 | 制約数が同じで一般のスクリプト処理が増加、詳細は未特定 |
| stripped / result_api | 24.5 | 値の辺が23→42、行の辺が24→38 |
| main / diagnostics / top_level_mutable_binding | 12.3 | 制約数が同じで一般のスクリプト処理が増加、詳細は未特定 |
| stripped / 06_multishot_ref_after_fork | 5.6 | 上界の要求は14→12。一般のスクリプト処理で増加、詳細は未特定 |

## 計測区間と CSV の読み方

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
python3 "$tool/build.py" "$out" 367c4c240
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
