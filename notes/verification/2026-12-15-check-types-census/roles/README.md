# 受け手だけの role、子モジュールの構造体とテストの分離

[次回の局所 handler、構成子、ファイルの検証](../cookbook/README.md)も参照。

Y3 `a72c5e0f5`、公開型の基準 `301c0cfdf`、Y2 `a58eefc31`。
[再現手順](../../../../tools/census/runs.md)と[前回](../parser/README.md)と同じ原本を使用した。
[モジュールとテスト](../../../../examples/README.md#モジュールとテスト)も参照。

## Y2 runtime 128 本

[原本別の実行・診断](demo.csv)には別枠の playground 11 本も含む。
負例は指定された標準出力と標準エラーを両方照合し、各出力を記録した。
前回一致した 19 本もこの条件を満たす。

正常例は 101/101 本が型検査と実行に成功した。報告点の割合は 101/128（78.91%）。
原文 65/90 本、fixture 展開 25/27 本、Y3 移植 11/11 本で、各分母には負例も含む。
Y2 の正常例 100 本と、巻き戻し後の値を検査する移植 1 本を正常例とした。
標準出力まで一致した正常例は 81 本。[差のある 20 本](stdout.csv) は前回と同じ。
負例を含めて型検査を通過したのは 112 本である。

負例の一致は 19 → 24/27 本。以下の 5 本が加わった。

|原本（拡張子を省略）|確認した内容|
|---|---|
|ambiguous_method_error|呼び出し位置、二つの `R.foo` の位置、曖昧さの診断|
|unresolved_method_no_impl_receiver_error|実装のない受け手が `int` であること|
|my_private_method_selection_deferred|companion の外では `owner::point` に `secret` フィールドが必要となること|
|record_literal_method_receiver_error|構成子の結果が関数でないことと、渡した関数が要求された record でないこと|
|test_runner_captured_output|一件成功、一件失敗の要約と失敗したテストの出力。成功側の出力が混ざらないことは [CLI のテスト](../../../../crates/yu-core/tests/cli_test_runner.rs) で検査|

残る 3 本も拒否したが、Y2 の診断条件と一致しないため未達とした。

- `missing_record_field_error.yu` の `{ a: 1 }.b` は §3.1 によりブロックと解釈され、
  フィールド `b` を調べる前に `a` が未定義となる。
- `pattern_mismatch_error.yu` は §3b.4 の網羅性検査で拒否する。Y2 は実行時の不一致を求める。
- `unhandled_nondet_effect_error.yu` は未処理の要求を型検査で拒否する。Y2 は実行時の診断を求める。

## 固定 610 件

[実行・診断と Lean の対応](execution.csv)、[推論時間の内訳](timing.csv)。
前回と全件の成否と表示済みの型が一致し、型検査は 279 件、実行は 261 件。
固定した Y2 runtime 原文は型検査 74/128、実行 66/128。
Y2 examples は型検査 22/34、実行 21/34。現行の examples は 41/41。
型検査で止まった 331 件の内訳は Unknown 128 件、Unsupported 72 件、
InconsistentTypes 59 件、Syntax 45 件、その他 27 件。実行で止まった 18 件には
意図したホスト拒否を含む。全失敗行に診断または実行時の詳細を記録した。

`my_private_struct_declaration.yu` では、未使用の関数の注釈も宣言位置で解決し、
兄弟モジュールからの `owner::hidden` の参照を拒否する。
現状の診断は `Unknown("hidden")` で、Y2 の private-access 専用の表示と関連位置は未対応。
[§2.2 の可視性](../../../../spec/02-declarations.md)と
[ModuleScope](../../../../lean/Fresh/ModuleScope.lean) の `allowed`、`nearest` を参照。
Rust が構文木から取り出したスコープとの一致は未証明。

## 速度

基準版と双方で公開型が確定した 193 件は CPU 19 に固定して交互に測った。
推論時間の中央値の合計は 47.50 ms から 52.05 ms へ増え、95 件で増加した。
ほかに基準版で失敗した 76 件に型が付き、`…` の 10 件が具体化し、
3 件は承認済みの `derives` と `from` の診断となった。

Y2 は前回と同じ計測結果を使った。双方が成功し両方の時間を測れた入力の合計を示す。
どちらの集合でも、比較できた各入力の両区間で Y3 の値が小さかった。

|集合|比較件数|Y3 推論|Y2 build_poly|Y3 実行|Y2 実行|
|---|---:|---:|---:|---:|---:|
|固定入力|236|111.44 ms|54,596.7 ms|80.70 ms|14,698.03 ms|
|runtime 正常例|99|833.43 ms|42,268.6 ms|57.88 ms|9,778.18 ms|

Y2 の固定入力 257 件は 8 秒で打ち切った。runtime 正常例で比較できなかった
`file_mock_public_ref_view_commit.yu` と `file_mock_text_with_rollback_on_error.yu` は
Y2 原文を同じ CLI と `--host unsupported` で 1 本ずつ再試行しても、どちらも 60 秒で打ち切った。
`build_poly` には推論以外の処理も含まれる。計測区間、並列度、移植したソースの差があり、
同条件での速度保証は未達である。

## 証明の範囲

- [UnaryRole](../../../../lean/Yulang/UnifiedInference.lean) は、確定した受け手の型と
  可視の辞書表を使い、候補なし、一意、曖昧の条件を示す。同じ候補の重複や列の順序に
  判定は依存しない。一意な宣言の本体を `infer` と `sound` に接続した。
  辞書表の収集、子の `where` と関連型、ソース位置の対応はこの定理の対象外である。
- [MethodVisibility](../../../../lean/Yulang/MethodVisibility.lean) は、既知の受け手と
  一つの候補について、選択位置での可視性、field 優先、外部からの private method の
  不可視性を扱う。後続の role や effect に候補がなく、字句的な祖先と band、
  フィールドの配置が与えられた場合である。
- [ShapeObservations](../../../../lean/Yulang/ShapeObservations.lean) は構造的な部分型関係で、
  record を関数として使えず、関数を record 引数として渡せないことを独立に示す。
  名目型を record に写す処理や明示的な変換は扱わない。
- [TestRoots](../../../../lean/Yulang/TestRoots.lean) は依存グラフから初期化位置を一度ずつ
  選び、無関係な初期化式の変更が失敗と出力を変えないこと、失敗までの出力の出現と
  中断した操作が推論した行の上界に収まることを示す。各初期化は入力を解決した
  閉じた式である。依存辺の抽出や VM のジャンプ先の正しさは未証明。
  実装は外部ファイルを隔離しない。標準 assertion と同じ文言の `abort` は区別できない。
- [設計上の仮定](../../../design/2026-12-15-unified-inference.md)も参照。
  [構文による調査](../../../../tools/census/lean_features.md)は 45 件が構文診断、
  565 件が未対応部分あり。各定理はソースから VM までの完全な対応を示さない。

## 検査

- `lean --trust=0 -DwarningAsError=true` で変更したモデル、依存する RuleInference、
  Yulang、Audit を検査した。統合モデル 94 件と構造型の観察 4 件の公理監査で、
  89 件は `propext` と `Quot.sound`、9 件は `propext` のみに依存した。
  全体監査には既存の `Classical.choice` 依存があり、`sorryAx` はなかった。
- yu-core と yu-playground の全機能のライブラリ・テスト 1,358 件、fmt、
  依存グラフ、workspace check、対象の Clippy、集計器 14 件、Wasm 11 例、
  ローカル Chromium 26 例と中断・再実行を検査した。公開サイトは変更していない。
