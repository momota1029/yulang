# 設定の節、parser の捕捉と Y2 正常例の実行

[次回の role・モジュールとテストの検証](../roles/README.md)も参照。

Y3 `04463dd82`、公開型の基準 `301c0cfdf`、Y2 `a58eefc31`。
[再現手順](../../../../tools/census/runs.md)と[前回](../server/README.md)と同じ原本を使用した。
[実行方法と制限](../../../../examples/README.md#文字列の照合)も参照。

## Y2 runtime 128 本

正常例の実行は 99 → 101 本、指定の診断に一致した負例は 17 → 19 本。
[原本別の結果](demo.csv)に別枠の playground 11 本も含む。

|入力|型検査と実行の成功|負例を含む母数|
|---|---:|---:|
|原文|65|90|
|一時ファイルを展開|25|27|
|Y3 に移植|11|11|
|計|101|128|

- Y2 で正常終了を求めた 100 本と、Y3 で巻き戻し後の値を検査するよう移植した
  `file_mock_text_with_rollback_on_error.yu` を合わせて正常例 101 本とした。
  Y2 の成功・失敗の指定は `normal_y2` にも残した。
- 実行に成功した正常例は 101/101。本数の報告に使う割合は 101/128（78.91%）。
  負例を含めて型検査を通過したのは 112 本。正常例 81 本は標準出力まで Y2 と一致した。
  [差のある 20 本](stdout.csv)には §7.6 の構成子表記や巻き戻し例の移植による差がある。
  正常終了だけで同じ意味とは判定できない。
- `config_parse_basic.yu` の新たな差は、3 個の文字列引数を
  `opt::just("8080")` から `opt::just "8080"` のように出す点だけだった。
  `get` は最後の値を返し、節一覧には同じキーの全項目を出現順に保持する。
- [parser_pattern_case.yu](../../../../tests/yulang/regressions/runtime/parser_pattern_case.yu)
  は `custom_parser` の行注釈だけを Y3 の `[parse]` に移植した。23 項目の標準出力が一致した。
  原文の 4 引数を持つ `parse` の注釈は受理できない。固定入力での原文の失敗を残した。

負例では `not_record_error.yu` がスカラーと要求された record の形を、
`unresolved_method_error.yu` が関数の `.show` に対する辞書不足とその位置を報告する。
どちらも新たに Y2 の条件に一致した。残る 8 本は以下のとおり。いずれも正常実行数には含めない。

|原本（拡張子を省略）|未一致の理由|
|---|---|
|ambiguous_method_error|role の宣言で止まり、重複した実装候補に到達しない|
|unresolved_method_no_impl_receiver_error|同じ宣言で止まり、具体的な受け手に対する辞書不足に到達しない|
|my_private_method_selection_deferred|子モジュールの struct 宣言で止まり、非公開メソッドの選択まで進まない|
|record_literal_method_receiver_error|型不整合の二つの形が診断に残らない|
|missing_record_field_error|§3.1 でコンマのない単一項目がブロックになり、`b` の射影前に `a` が未定義になる|
|pattern_mismatch_error|Y3 では §3b.4 により網羅性の静的エラーになる|
|unhandled_nondet_effect_error|未処理の要求が静的エラーになる。Y2 は実行時の診断を求める|
|test_runner_captured_output|失敗した束縛の名前、出力の分離、件数の要約がない|

## 固定 610 件

[実行・診断と Lean の対応](execution.csv)、[推論時間の内訳](timing.csv)。
前回の公開型 277 件はすべて一致した。設定ファイルの原文と整形版が加わり、
型検査 279 件、実行 261 件。型検査で止まった 331 件のうち Unknown は 127 件、
Unsupported は 79 件、InconsistentTypes は 57 件、Syntax は 45 件。
実行で止まった 18 件には意図したホスト拒否を含む。
全失敗行に診断または実行時の詳細を記録した。

固定した Y2 runtime の原文だけでは型検査 74/128、実行 66/128。
Y2 examples は型検査 22/34、実行 21/34。現行の examples は 41/41。
現在の playground 11 本と、固定入力に残した診断用の旧例は別に集計した。

## 速度

基準版と双方で公開型が確定した 193 件の推論時間は CPU 19 に固定して交互に測った。
中央値の合計は基準版 47.55 ms、今回 51.28 ms。88 件で増加した。このほか、
基準版の `…` 10 件が具体化し、3 件は承認済みの `derives` と `from` の診断となった。
基準版で失敗していた 76 件に型が付いた。

Y2 には前回と同じ計測結果を使用した。固定入力の 236 件とデモの 99 本が比較可能で、
推論・実行の各計測区間で Y3 が長かったものはなかった。デモの測定値を以下に示す。

|原本|Y3 推論|Y2 build_poly|Y3 実行|Y2 実行|
|---|---:|---:|---:|---:|
|config_parse_basic|14.18 ms|120.1 ms|89 µs|3.4 ms|
|parser_pattern_case（Y3 は移植）|8.35 ms|738.4 ms|71 µs|15.5 ms|

Y2 の固定入力 257 件は 8 秒で打ち切った。`build_poly` は推論以外の処理を含み、
実行の計測区間や並列度も異なるため、同条件での速度保証は未達。
現状の `sections` は各節について全項目を走査する。節数と項目数を同時に増やした場合の
性能はこの 1 例で判断できない。

## 証明の範囲と検査

- [RuleInference](../../../../lean/Yulang/RuleInference.lean) の `inferred_attempt` は
  推論した閉じた関数から、照合に成功した値の型とすべての応答経路の行上界を導く。
  `attempt_least` は atom を返す関数全体での最小性、`prefix_whole` は末尾検査との関係を示す。
  動的な関数呼び出しを含む列では、`rule` 内の選択や反復は未対応。
- [UnifiedInference](../../../../lean/Yulang/UnifiedInference.lean) の `nestedProjection` は
  任意長の入れ子の有限列を積で観察したときの推論と読み戻しを扱う。
  `mapPairProjection` は要求と再開の木を保ち、`orderedMap_sound` は各要素の上界を与える。
  VM の列は可変長の入れ子一段までで、可変幅の行を添字で置き換える処理は未対応。
- [設計上の仮定](../../../design/2026-12-15-unified-inference.md)を参照。
  ソース変換、VM 内部表現、実際の反復、カーソル更新の正しさは未証明。
  [構文による調査](../../../../tools/census/lean_features.md)は 45 件が構文診断、
  565 件が未対応部分あり。構文や出力の一致だけでは証明済みとしない。
- `lean --trust=0 -DwarningAsError=true` で Fresh.Rule、統合モデル、
  RuleInference、Yulang、Audit を検査した。統合モデルの監査 62 件中 57 件は
  `propext` と `Quot.sound`、5 件は `propext` のみに依存した。
  全体の監査には既存の `Classical.choice` 依存があり、`sorryAx` はなかった。
- yu-core と yu-playground の全機能のライブラリ・テスト 1,344 件、fmt、
  依存グラフ、workspace check、対象の Clippy、集計器 12 件、Wasm 11 例、
  ローカル Chromium 26 例と中断・再実行を検査した。公開サイトは変更していない。
