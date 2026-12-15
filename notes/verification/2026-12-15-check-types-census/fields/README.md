# 保存した関数の型、宣言からの辞書選択と原文の実行

[前回](../cookbook/README.md)からの変更。Rust と計測用 CLI は `5e50e8524`、
現行 examples は `d539d8334`、Lean は `f77f30dc6`、照合器は `875f9413a`。
Y2 は `a58eefc31`。原文の比較元は Y3 `a64edb2e9` で同じ手順を適用した。

## 原文の結果

[手順](../../../../tools/census/raw_runs.md)、
[計測条件](raw.md)、[全入力と出力](raw.csv)、
[未実行・診断・出力差の理由](reasons.csv)を参照。
Y2 と同じソースのバイト列を検査し、置換や移植をせず、負例は別に判定した。

|集合|型検査成功|正常実行（前回 → 今回）|標準出力の完全一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128 本|74|65 → 65|49|22 / 28|
|examples 34 本|26|25 → 26|22|対象外|

- 新しく成功した [yumark_effectful_injection_capstone.yu](../../../../examples/yumark_effectful_injection_capstone.yu)
  は文書の構築と描画を分ける。二つの関数の戻り値は `html_node` と `str`。
  それぞれの起動で時計を読む。時刻の異なる 3 本と
  [§7.6](../../../../spec/07-display.md) の表記差を含む 17 本は不一致とした。
  Y2 側が時間切れの examples 4 本も分母に残した。
- 原文のまま正常終了しない 71 本には、期待した診断 22 本、Y2 テスト用の
  置換が必要な 27 本、仕様差 12 本、診断差 1 本、サブモジュールを単独で
  起動した 1 本、未対応 8 本を含む。仕様差の根拠は
  [§3.1](../../../../spec/03-expressions.md)、[§3b.4](../../../../spec/03b-patterns.md)、
  [§3c.6–7](../../../../spec/03c-control.md) と旧参照用の糖衣を戻さない設計判断、
  [§4.6](../../../../spec/04-types.md) である。置換と未対応は完了に数えない。
- 固定入力では runtime で 66 本が実行に成功する。こちらは
  `test_runner_captured_output.yu` に対しても通常の実行を行う。原文の表は
  Y2 の指定どおり `test` で失敗と出力を検査し、診断一致にのみ含めた。
- 現行 examples は 46 本で型検査・実行に成功。playground は Wasm 11 本と
  ブラウザの 26 項目が通った。公開サイトの更新は行っていない。
- [展開と移植を含む参考値](demo.csv)は原文 65、展開 25、移植 11 の合計 101 本。
  この集合は移植で正常例に変えた 1 本を含むため負例は 27 本で、診断は 24 本一致。
  [正常例の出力差](stdout.csv)もこの集計用である。原文の報告点 90 本とは別に扱う。
  runtime の正常例 100 本中 25 本に置換が要るため、置換を必要とする入力を
  除いた正常例は 75 本。現在の計数方法では報告点に達しない。

## 固定入力と時間

[固定 610 件](execution.csv) のうち型検査 289 → 291、実行 273 → 275。
増加分は同一の Yumark 例の原文とコメント除去版。前回の成功 289 件の公開型は
すべて同じだった。検査で止まった 319 件は Unknown 129、Unsupported 60、
InconsistentTypes 57、Syntax 45、Unhandled 5、Arity 4、BeforeInitialization 4、
ModuleLoad 3、AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・MissingImpl・
UnknownDeriveField 各 2、Ambiguous・UnsatisfiedDerive 各 1。
Unknown の 54 件にはテスト用の置換記号があり、Unsupported のうち
TypeExpression が 17 件、TypeDeclaration が 13 件を占める。
残る実行失敗 16 件を含めて各行に `diagnostic` または `run_detail` を残した。

[交互計測](timing.csv)は CPU 19 で基準版 `301c0cfdf` と比較した。
共通の成功 193 件の推論時間の中央値合計は 204.48 → 246.69 ms、117 件で増加。
最大の増加は `instant_duration_core.yu` の 3.53 ms で、一般の推論区間が最も増えた。
基準版から 88 件を受理し、10 件の `…` が具体化した。3 件は承認済みの
`derives` 2 件と `from` 1 件の診断に変わった。

両処理系で成功し、両区間を計測できた入力の合計を示す。原文の 2 行は
上の正常実行と固定集合の対応する行を突き合わせた内訳である。

|集合|件数|Y3 推論|Y2 build_poly|Y3 実行|Y2 実行|
|---|---:|---:|---:|---:|---:|
|固定入力|248|588.33 ms|59,057.30 ms|230.92 ms|14,724.05 ms|
|原文 runtime|65|220.63 ms|16,741.80 ms|130.62 ms|8,726.34 ms|
|原文 examples|26|66.28 ms|5,720.40 ms|7.01 ms|66.97 ms|

Y2 は前回と同じ保存済みの計測値。固定 610 件のうち 257 件は時間切れ、
48 件はエラー。build_poly は推論以外も含む。環境負荷や標準ライブラリの
キャッシュ状態も異なるため、言語全体の速度の保証には使えない。

## 統合証明の範囲

[設計文書 §6 と §8](../../../design/2026-12-15-unified-inference.md)を参照。
今回、§6 の未対応項目から外れたものは **0 件**。次の 6 件を残す。

1. 宣言の解決。[FieldInference](../../../../lean/Yulang/FieldInference.lean)
   が宣言と環境から field の位置を決める。宣言の可視性、仮引数の配置、
   グローバルな初期化の順序は導出していない。
2. 辞書。[MethodInference](../../../../lean/Yulang/MethodInference.lean)
   は固定した要求について候補を選び、子の辞書をたどり、関連型から決めた配置を
   宣言の本体と照合する。具体化ごとに異なる辞書、関連行、配置への写像が残る。
3. 再帰する実行。辞書の構造的減少はプログラムの再帰を扱う根拠にはならない。
4. 一般の payload。要求の引数と応答は共通の atom に限る。
5. 全座標が 0 でない捕捉。現在の捕捉条件を任意の境界へは拡張していない。
6. Rust の伝播とスキームの対応。[照合結果](agreement.csv)は
   15 個のプログラムから得た 39 の公開型に限る。実測行を受理し、空行と別の行を拒否し、
   Rust と Lean がそれぞれ実行した最初の要求も一致した。キーを交換した負の対照は 2 件とも
   `wrong-request`。一般の翻訳とスキーム全体の対応は未証明。

既存の制約伝播で局所変数が残る場合に、最大 4 通りの選択肢を投影する。
`Projection.propagate_exact` は元のスキームの解釈が変わらないことを扱う。
この上限は言語の制限ではない。選言を含む最小解の一般の構成は残る。
固定集合の `lean_syntax` は構文診断 45 件、未対応あり 565 件で、
個別の入力全体の健全性を結論していない。

## 検証

Rust の yu-core と yu-playground で 1,371 件。fmt、check-graph、workspace check、
両 crate の clippy、計測用 Python の 14 件と原文集計の 5 件を実行した。

Lean は `--trust=0 -DwarningAsError=true` で変更したモジュールと依存先の検査、
`Yulang.lean` と `Audit.lean` を実行。変更周辺の `#print axioms` 151 件は
128 件が `propext` と `Quot.sound`、20 件が `propext` のみ、3 件が公理なし。
`FieldInference.sound` と `MethodInference.sound` はともに最初の組に入る。
全体の監査は既存の `Classical.choice` を許す。全体の監査開始後に追加した
`ValidDecls (demo 0 5)` の検査例を含む最終版でも、該当モジュール全 70 宣言の
公理監査を行い、上の 151 件の出力が変わらないことを照合した。
