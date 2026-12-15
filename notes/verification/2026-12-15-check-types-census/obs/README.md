# 符号付きの捕捉、形式ごとの辞書、レコードの表示と更新

2026-12-16。Y3 `7592bbb48`、Y2 `a58eefc31`、比較基準 `301c0cfdf`。
[前回](../guide/README.md)と同じ固定集合を使用した。

## §6 の範囲

[設計文書](../../../design/2026-12-15-unified-inference.md)の残り 6 項目のうち、
出発点の重みを 0 に限らない捕捉を解消した。`95f84ba99` の
`SignedHandler.companion_sound` は、任意の出発点から境界をすべて通った後に
全座標が 0 になった要求だけを捕捉する評価器を扱う。浅い再開を含む。
一般の宣言解決、辞書、再帰する実行、一般の payload の型付け、
Rust の伝播とスキームの対応の 5 項目は残る。

`a9dc2049a` は具体的な形式を子の辞書にも渡す前提を扱う。
[HTML と Markdown の小実験](yumark/README.md)は原文の実行数から除いた。
[ガイドの表](../../../../web/docs/README.md)は `ab54f434e` で無名 record の表示と
構造体の項目の更新が加わり、13 項目を実装または仕様差に分類した。
`RecordObservation.display_sound` は純粋な表示による行の保存、
`select_exact` は可視性を含む項目の選択、`preserve` と `update_sound` は
指定した必須項目の置換を扱う。

[格納した関数の行](agreement.csv)は 39 件一致。[更新後の値と表示](writes.csv)は、
幅 2、3、4、宣言順と逆順、全ての書き込み・読み出し位置の組合せ 58 件が一致した。
[検査器](../../../../tools/census/record_writes.py)は Rust で公開した型名の保存を確認し、
[Lean](../../../../tools/census/RecordWrites.lean)で正規化した更新と射影を推論、評価する。
整数を atom に写し、純粋な結果の具体化が決定できた場合だけ照合する。
一般のソースからの変換と型スキーム全体の一致は未証明。

## 原文と固定集合

[実行条件](raw.md)と[全件の結果](raw.csv)。Y2 のハーネスによる一時ファイルと
パス置換を含み、[移植版を含む集計](demo.csv)と[表示差](stdout.csv)は参考値とした。

|集合|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|101|90|71|24 / 28|
|うち置換なし 101|74|65|49|22 / 26|
|うち一時ファイルあり 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

ファイル内容の指定 20 件は全件一致。いずれも前回と同じ。
[標準出力一致に含めなかった 68 件](reasons.csv)は期待した診断 24、表示差 20、
仕様差 12、未対応 7、時刻 3、単独起動位置の違い 1、診断差 1。
未対応は Yumark の 6 本と `parser_pattern_case.yu`。

[固定 610 件](execution.csv)は型検査成功 301 件、実行成功 285 件。
前回成功 301 件の公開型はすべてバイト単位で一致した。基準版からの拒否への
変更は承認済みの診断 3 件で、各行の `approved` に記録した。失敗全件に
`diagnostic` または `run_detail` があることを検査した。型検査失敗 309 件は
Unknown 127、InconsistentTypes 57、Unsupported 52、Syntax 45、Unhandled 5、
Arity と BeforeInitialization 各 4、ModuleLoad 3、UnknownDeriveField・
AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。固定集合は fixture 置換前の入力である。
`lean_syntax` は構文エラー 45 件、未対応あり 565 件。

## 時間と検証

[交互計測](timing.csv)で基準版と共通の成功 193 件の推論中央値の合計は
54.10 → 60.06 ms。95 件で増加した。次表は両言語で測れた入力の合計。
Y2 は保存値で実行環境と計測区間が異なる。

|集合|件数|Y3 推論 ms|Y2 build_poly ms|Y3 実行 ms|Y2 実行 ms|
|---|---:|---:|---:|---:|---:|
|固定集合|255|148.96|66982.40|93.40|14729.88|
|runtime 置換なし|65|57.63|16741.80|53.78|8726.34|
|runtime 一時ファイルあり|25|434.16|7680.40|10.91|1024.05|
|examples|27|18.29|5946.30|3.75|67.48|

Lean は `--trust=0 -DwarningAsError=true` で検査。公理監査は Yulang 291,962 宣言、
SpecExamples 41 宣言で許可リスト内。変更周辺の 223 件のうち 7 件は公理なし、
26 件は propext、179 件は propext と Quot.sound、11 件はさらに Classical.choice
に依存する。最後の群に表示の行保存 2 件を含む。

yu-core と yu-playground の全機能テスト 1,400 件、現行 examples 47 本の型検査と実行、
Wasm 11 本、ブラウザ 26 項目が成功。fmt、check-graph、workspace check、
yu-core と yu-playground の Clippy、計測用 Python 14 件と原文集計 7 件が成功した。
