# 型に付属する method と callback の中間計測

Y3 `fc53ec489`、Y2 `a58eefc31`、交互計測の基準版 `301c0cfdf`。
[前回](../fields/README.md)と同じ固定 610 件を使った。
2026-12-15 の決定により、runtime では Y2 ハーネスが指定する
一時ファイルの作成とパス置換を原文の実行条件に含める。前回記載の
75 本の上限はこの数え方では適用されない。移植したプログラムは除外した。

|集合|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|101|90|71|24 / 28|
|うち置換のない 101|74|65|49|22 / 26|
|うち一時ファイルを使う 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

ファイル内容の指定 20 件は全件一致。90 本は集計条件変更時点で既に到達。
examples では `effect-hygiene/03_data_position_private_tail.yu` が新たに動いた。
公開型に出るのは受け手の残余行とコールバックの行で、`tick` は残らない。
Y2 の変数の交差を使う表示とは異なる。現行 47 本、Wasm 11 本、ブラウザ 26 項目、
Rust 1,378 件と、格納した関数についての Rust・Lean・実行結果の照合 39 件が成功した。

固定集合の入力バイト列は従来どおり。型検査 291 → 301、実行 275 → 285。
既に成功していた 291 件の公開型は一致。失敗 309 件は Unknown 127、
InconsistentTypes 57、Unsupported 52、Syntax 45、Unhandled 5、
Arity と BeforeInitialization 各 4、ModuleLoad 3、UnknownDeriveField・
AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。実行段階の失敗は別に 16 件。

`tools/census/inference_time` の交互計測で、基準版と共通の成功 193 件の
推論時間の中央値合計は 95.36 → 104.03 ms。両言語で区間を測れた入力の合計を示す。
Y2 は保存した値。実行環境と区間の差があるため、言語間の速度比には使わない。

|集合|件数|Y3 推論 ms|Y2 build_poly ms|Y3 実行 ms|Y2 実行 ms|
|---|---:|---:|---:|---:|---:|
|固定集合|255|243.29|66982.40|109.87|14729.88|
|runtime 置換なし|65|87.32|16741.80|63.47|8726.34|
|runtime 一時ファイルあり|25|432.52|7680.40|12.74|1024.05|
|examples|27|27.85|5946.30|4.59|67.48|

Lean は `CallbackFold` と `CompanionInference` を追加し、全体監査で
Yulang の 291,509 宣言と SpecExamples の 41 宣言が許可された公理の範囲に収まった。
`CompanionInference.sound` は propext と Quot.sound のみ。名前の位置の
補題二つは Classical.choice も使う。§6 の残件は宣言の解決、辞書、再帰する実行、
一般の payload、非零の重みでの捕捉、Rust の伝播とスキームの対応の 6 項目で、解消は 0。
