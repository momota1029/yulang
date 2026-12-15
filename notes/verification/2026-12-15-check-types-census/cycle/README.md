# 再帰の有限観測と handler の再設置

2026-12-16。Y3 `0d586ef32`、Y2 `a58eefc31`、比較基準 `301c0cfdf`。
Rust の変更は `b8dde5971` までで、計測用のビルドは `d56983a9b` と同一の Rust ソースを使った。
[前回](../obs/README.md)と同じ 610 件をファイル名と全バイトで照合した。
Y2 の入力、実行時の置換条件、ホスト指定はすべてコミットで固定した。
[計測手順](../../../../tools/census/runs.md)の `--source-root` で Y3 の資料と移植版を選ぶ。

## §6 の範囲

[設計文書](../../../design/2026-12-15-unified-inference.md)の未対応 5 項目のうち、
再帰する実行を解消した。`24e14c4ce` の
[RecursiveExecution.sound](../../../../lean/Yulang/RecursiveExecution.lean) は
任意の再帰関数群を含むプログラムについて、任意のスキームの解、対応する環境、
全ての有限観測と展開深さを扱う。展開を増やしても閉じたコードでの観測は保存される。
関数群の形は解決済みとする。一般の宣言解決、role 辞書、一般の payload、
Rust の伝播とスキームの対応は残る。

[再帰の照合](recursive.csv)は 42 件一致。
`loop x = loop (ticks::ask x)` について、CLI の公開型 `int -> [ticks] never` と
[Lean の最小解](../../../../lean/Yulang/RecursiveStream.lean)を対応させた。
入れ子の catch で任意に選んだ応答を渡す 21 件と、再帰する handler が
次の整数で再開する 21 件について、各要求の引数を順番に照合した。
後者では handler の公開型と最後の戻り値も Rust 側で確認した。
Lean は生成した再帰のコードを指定の応答で駆動する。Rust 側の観測用 handler
自体を Lean に変換する検査は含まない。[格納した関数の行](agreement.csv)は
39 件、[レコード更新](writes.csv)は 58 件が一致した。

```sh
(cd lean && lake build Yulang.RecursiveStream)
python3 -B tools/census/recursive_requests.py "$ROOT/recursive" --bin "$CLI"
```

## 原文と固定集合

[実行条件](raw.md)と[ファイル別の結果](raw.csv)。Y2 の一時ファイル置換は
原文の実行条件に含めた。[移植版を含む結果](demo.csv)と[出力比較](stdout.csv)は参考値。

|集合|型検査成功|正常実行|標準出力一致|負例の診断一致|
|---|---:|---:|---:|---:|
|runtime 128|101|90|71|24 / 28|
|うち置換なし 101|74|65|49|22 / 26|
|うち一時ファイルあり 27|27|25|22|2 / 2|
|examples 34|27|27|23|対象外|

前回から増減なし。ファイル内容の指定 20 件は全て一致した。
[標準出力一致に含めなかった 68 件](reasons.csv)は期待した診断 24、表示差 20、
仕様差 12、未対応 7、時刻 3、起動位置 1、診断差 1。
未対応は Yumark 6 本と `parser_pattern_case.yu`。

[固定 610 件](execution.csv)は型検査成功 301 件、実行成功 285 件。
前回成功した 301 件の公開型が全てバイト単位で一致した。基準版からの拒否への
変更は承認済みの診断 3 件。型検査失敗 309 件と実行時失敗 16 件の全件に
`diagnostic` または `run_detail` がある。型検査の内訳は Unknown 127、
InconsistentTypes 57、Unsupported 52、Syntax 45、Unhandled 5、
Arity と BeforeInitialization 各 4、ModuleLoad 3、UnknownDeriveField・
AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。固定集合は fixture 置換前の入力である。
`lean_syntax` は構文エラー 45 件、未対応あり 565 件。

## 時間と検証

[交互計測](timing.csv)の基準版と共通の成功 193 件で、推論中央値の合計は
58.56 → 65.77 ms。102 件で増加した。次表は両言語で測れた入力の合計。
Y2 は保存値で実行環境と計測区間が異なる。

|集合|件数|Y3 推論 ms|Y2 build_poly ms|Y3 実行 ms|Y2 実行 ms|
|---|---:|---:|---:|---:|---:|
|固定集合|255|165.35|66982.40|96.38|14729.88|
|runtime 置換なし|65|63.68|16741.80|56.24|8726.34|
|runtime 一時ファイルあり|25|453.14|7680.40|11.26|1024.05|
|examples|27|20.78|5946.30|3.62|67.48|

Lean は `--trust=0 -DwarningAsError=true` で検査。公理監査は Yulang 292,231 宣言、
SpecExamples 41 宣言で許可リスト内。`RecursiveExecution.sound` と
`Stream.least` の公理は propext、Classical.choice、Quot.sound。

yu-core と yu-playground の全機能テスト 1,401 件、現行 examples 47 本の型検査と実行、
Wasm 11 本、ブラウザ 26 項目が成功。fmt、check-graph、workspace check、
yu-core と yu-playground の Clippy、計測用 Python 14 件と原文集計 8 件が成功した。

## 操作ごとの送受信の型を導入した後の再検査

2026-12-16。[操作の署名と証明範囲](../../../design/2026-12-15-unified-inference.md)。
再帰の例で送受信をともに int とした。比較用の CLI を変えずに
[再帰の照合](recursive.csv)を再実行し、全 42 件の結果が同じファイルとバイト単位で一致した。
Lean の変更モジュールと Audit.lean は `--trust=0 -DwarningAsError=true` で検査した。
Yulang 292,473 宣言と SpecExamples 41 宣言が公理の許可リスト内だった。
`RecursiveExecution.sound` の公理は propext、Classical.choice、Quot.sound。
`OperationPackets.compile_exact`、`send_bounds`、`record_send` は propext、Quot.sound。

§6 の未対応は 4 項目のまま。操作ごとの一階の値についての証明を追加した。
関数を含む一般の payload、宣言解決、一般の role 辞書、Rust の伝播とスキームの対応が残る。
コンパイラの Rust ソースに変更はないため、固定集合、Y2 原文と所要時間は
上記の同一実装の測定を参照する。[Yumark の規模別比較](yumark/README.md)は
別の合成入力であり、原文の成功数に含めない。
