# 文字列用の parse の型引数

2026-12-16。Y3 `2c056b6f6`、Y2 `a58eefc31`、基準版 `301c0cfdf`。
[前回](../cycle/README.md)と固定 610 件のファイル名と全バイトを照合した。
[実行条件](raw.md)と[原文の全結果](raw.csv)は[原文計測の手順](../../../../tools/census/raw_runs.md)に従う。

|集合|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|102|91|72|24 / 28|
|うち置換なし 101|75|66|50|22 / 26|
|うち一時ファイルあり 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

原文で新たに成功したのは `parser_pattern_case.yu`。23 個の結果を含む出力が
Y2 の指定と一致した。リポジトリの同名例も原文に戻してバイト単位で照合した。
[参考用の移植込み集計](demo.csv)はリポジトリにある例を一律に port と数えるため、
この例も port に入る。原文の集計は別に Y2 のコミットから読み取る。
ファイル内容 20 件は全て一致。[標準出力一致に含めなかった 67 件](reasons.csv)は
期待した診断 24、表示差 20、仕様差 12、未対応 6、時刻 3、起動位置 1、診断差 1。
未対応の 6 件は全て Yumark の例。合成文書での[規模別計測](../cycle/yumark/README.md)と区別する。

[固定集合](execution.csv)は型検査成功 302、実行成功 286。変わったのは上記原文のみ。
前回成功した 301 件の公開型は全てバイト単位で一致した。型検査失敗 308 件と
実行時失敗 16 件の全件に diagnostic または run_detail がある。
型検査失敗は Unknown 127、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。
lean_syntax は構文エラー 45、未対応あり 565。

## §6 と実装の照合

[補完の定理](../../../../lean/Yulang/ParseInterface.lean)で用いる resolve と
[CLI の照合器](../../../../tools/census/ParseInterface.lean)を使い、4 位置のそれぞれで
省略記号、一致する型、異なる型を組み合わせた。全省略も含め
[82 件](slots.csv)で一致。17 件は公開型まで、65 件は不一致の診断まで検査した。
これは標準の文字列用 handler での補完の検査。異なる実例の同時推論は扱わない。

```sh
(cd lean && lake build Yulang.ParseInterface &&
  lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ParseInterface.lean "$CLI")
```

[再帰 42 件](../cycle/recursive.csv)、[格納した関数 39 件](../cycle/agreement.csv)、
[更新 58 件](../cycle/writes.csv)も再実行し、保存済みの CSV と全て一致した。
[SCC 縮約の検査](../projection/README.md)を含む Lean の全体監査は
`--trust=0 -DwarningAsError=true` で Yulang 292,675 宣言、SpecExamples 41 宣言が
許可リスト内。ParseInterface.sound と SccProjection.sound は propext、
Classical.choice、Quot.sound を使う。
[§6 の未対応](../../../design/2026-12-15-unified-inference.md)は一般の宣言解決、
role 辞書、一般の payload、Rust の伝播とスキームの対応の 4 項目のまま。

## 時間と検証

[交互計測](timing.csv)で基準版と共通の成功 193 件の推論中央値の合計は
79.58 → 89.09 ms。98 件で増加した。別の検証処理も並行したので絶対時間には
負荷の影響がある。[計測手順](../../../../tools/census/runs.md)に沿い、両言語で測れた
入力の合計を示す。Y2 は保存値で、計測区間と環境は異なる。

|集合|件数|Y3 推論 ms|Y2 build_poly ms|Y3 実行 ms|Y2 実行 ms|
|---|---:|---:|---:|---:|---:|
|固定集合|256|228.26|67720.80|88.48|14745.38|
|runtime 置換なし|66|95.51|17480.20|50.82|8741.84|
|runtime 一時ファイルあり|25|420.95|7680.40|10.61|1024.04|
|examples|27|25.53|5946.30|3.55|67.48|

yu-core と yu-playground の全機能テスト 1,405 件、現行 examples 47 本、
playground の CLI 11 本、計測用 Python 22 件が成功した。fmt、check-graph、
workspace check、両パッケージの Clippy（全機能、全ターゲット、--no-deps）が成功。
依存先まで含めた Clippy は chasa-recover の既存の警告 5 件で停止した。
今回はブラウザと Wasm の実行を再検査していない。
