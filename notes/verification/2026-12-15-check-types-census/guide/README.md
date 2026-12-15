# ガイドの 11 項目と Y2 原文の再測定

Y3 `8e73914fd`、Y2 `a58eefc31`、交互計測の基準版 `301c0cfdf`。
[前回](../companions/README.md)と同じ固定集合。ガイドの例は回帰テストに追加し、
固定集合の分母と実行数には加えていない。

## ガイド

[表](../../../../web/docs/README.md)の 11 項目について、次の形を検査した。

|対象|確認したこと|変更|
|---|---|---|
|struct と impl の 3 項目|宣言後、with 内、型引数付きの受け手から単項 role と関連型を選ぶ|6d6ae1cbf|
|enum の 2 項目|複数引数の二つの書き方と名前付き項目の照合|011a395fc|
|名前付きの計算引数|値の型変数を共有し、各出現の行を独立に扱う|d60f4cfe8|
|list パターン|裸の残余と前後の要素。空と長さ 1 の腕だけなら未網羅|6215e4d16、84de598e1|
|list の項目|§4.1 の `list int` を使用。`[int]` は仕様差|1ecce6417|
|未確定の受け手|§6.4 により未注釈の `xs.map` は field。`show_all (xs: list 'a)` は int、bool の両方で実行|8ed5f6604|
|record 更新|単一項目の初期値は §3.1 の `{x:1,}`。更新時のほかの必須項目と過去の読み出しを保存|525594d34|
|文字列の順序|Unicode スカラー列の辞書順。正規化しない|dde5eb168|

## 原文

[原文ごとの実測](raw.csv)と[条件](raw.md)。Y2 のハーネスが指定した一時ファイルの
準備とパス置換を含む。移植版の成功は除外した。

|集合|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|101|90|71|24 / 28|
|うち置換のない 101|74|65|49|22 / 26|
|うち一時ファイルを使う 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

ファイル内容の指定 20 件は全件一致。上の実行数、出力一致数は前回と同じ。
[原文の出力一致に含まれなかった 68 件](reasons.csv)には、期待した診断 24、
表示差 20、仕様差 12、未対応 7、時刻 3、単独起動位置の違い 1、診断差 1 を含む。
Y2 で時間切れの examples 4 本は分母に残した。[移植を含む計測](demo.csv)と
[その出力差](stdout.csv)は参考値。現行 examples は 47 本で公開型に省略がなく、
実行も成功。playground は Wasm 11 本とブラウザ 26 項目を検査した。

## 固定集合と時間

[固定 610 件](execution.csv)は型検査 301 件、実行 285 件。前回成功 301 件の
公開型出力はバイト単位で一致した。基準版で成功していた 3 件の拒否は
`derive_unknown_via_field`、`derive_unsatisfied_field`、
`error_auto_up_no_from` の承認済みの診断。各行の `approved` に記録した。

型検査失敗 309 件の内訳は Unknown 127、InconsistentTypes 57、Unsupported 52、
Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField・AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。
固定入力は未展開なので Unknown に置換記号由来の 54 件を含む。
Unsupported のうち TypeExpression は 17 件、TypeDeclaration は 7 件。
実行失敗 16 件はホストの機能を使えない場合の負例 8 本とコメント除去版。
全失敗に `diagnostic` か `run_detail` があることを照合した。

[交互計測](timing.csv)で基準版と共通の成功 193 件の推論中央値の合計は
65.13 → 73.45 ms。102 件で増加。以下は両言語で区間を測れた入力の合計。
Y2 は保存値で実行環境と計測区間が異なる。

|集合|件数|Y3 推論 ms|Y2 build_poly ms|Y3 実行 ms|Y2 実行 ms|
|---|---:|---:|---:|---:|---:|
|固定集合|255|182.51|66982.40|93.60|14729.88|
|runtime 置換なし|65|72.42|16741.80|51.22|8726.34|
|runtime 一時ファイルあり|25|430.85|7680.40|11.17|1024.05|
|examples|27|22.99|5946.30|3.93|67.48|

## §6 と検証

[設計文書](../../../design/2026-12-15-unified-inference.md)に各機能の核での扱いを記した。
解決済みの配置と腕、有限列、積の更新、型が決まった文字列比較などを扱う。
宣言解決、辞書、再帰する実行、一般の payload、非零の重みでの捕捉、
Rust の伝播とスキームの対応の 6 項目が残り、今回の解消は 0。
[格納した関数の公開型と実行の照合](agreement.csv)は 39 件一致。
固定集合の `lean_syntax` は構文エラー 45 件、未対応あり 565 件。

Lean は `--trust=0 -DwarningAsError=true` で検査。公理監査は Yulang 291,808 宣言、
SpecExamples 41 宣言で許可リスト内。変更周辺の公理出力 202 件のうち
5 件が公理なし、26 件が propext、162 件が propext と Quot.sound、
9 件が加えて Classical.choice に依存する。

yu-core と yu-playground は全機能で 1,395 件成功。再帰する文字列比較を追加して
arithmetic の 24 件を再検査した。yu-syntax は単体 1,721 件成功、1 件無視、
統合 11 件と 13 件成功。fmt、check-graph、workspace check、yu-core と
yu-playground の Clippy、計測用 Python 14 件と原文集計 7 件が成功。
yu-syntax 単独の厳格な Clippy には変更外の既存指摘が残る。
