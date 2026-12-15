# 独自の参照の内容型と読み出し

2026-12-16。[前回](../lexical-files/README.md) に続き、`024cc2a2e` を検査した。

## §6 と実装の範囲

`pub r: ref 'e str = ref {run: \f -> {f 42; ()}}` を `7bfb9f7b2` は受理し、
公開型を省略して `r.get()` が 42 を返した。同じ型を関数の仮引数に書くと拒否していた。
値の注釈と関数の結果でも、参照の読み書きが共有する型を制約すると、
使わない場合も `InconsistentTypes` となった。行の穴 `_` は出現ごとに独立する。
[回帰テスト](../../../../crates/yu-core/tests/script_reference_annotations.rs) で
二回目のコールバック、ローカル変数を捕捉する参照、数値変換、読み出しの失敗も検査した。
対象は行変数または穴と、プリミティブの内容型を持つ注釈。

[ReferenceRead.sound](../../../../lean/Yulang/ReferenceRead.lean) は
[§6 追補](../../../design/2026-12-15-unified-inference.md) の具体化の下で、
最初のコールバックからの読み出しに成功すれば内容型に収まることを導く。
`lake build --wfail` は 1,550 件で完了。公理監査は Yulang 102,930 宣言、
SpecExamples 41 宣言を通過し、Lean CI の実行例 13 本も成功した。
`ReferenceRead.first_valid` の依存は propext と Quot.sound、
`ReferenceRead.sound` はこれに Classical.choice が加わる。

[照合器](../../../../tools/census/ReferenceRead.lean) は 0～3 回の呼び出しで、
各回の引数に定数と外側への要求を組み合わせる。外側は要求に 1 を足して再開する。
[全 15 通り](reads.csv) で Lean の推論から得た配置での実行と CLI の値・失敗が一致した。
後続の呼び出しだけに要求がある場合も静的な行に残ることを別途検査した。
照合器では unit を 0 に消去しており、具体化の成立や一般の変換の正しさは検査していない。
宣言の解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の
4 項目は引き続き未完了。今回消えた項目はない。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ReferenceRead.lean "$PWD/../target/release/yulang"
```

## 互換性

[原文](raw.md) は Y2 のテストハーネスによる置換を含む。
[runtime](raw.csv) は型検査 102/128、正常終了 91/128、標準出力一致 72/128、
負例の診断一致 24/28。examples は型検査・正常終了 28/34、標準出力一致 24/34。
旧参照構文を現行の `ref` と `run` に移したファイル操作の 3 例は
`ref _ str` の注釈を残して動いた。原文の成功には含めていない。
[現行の examples と playground](../module-paths/current.csv) の計 58 本は
型の省略がなく、全件が型検査とネイティブ実行に成功した。

`cargo fmt --all --check`、`cargo xtask check-graph`、
`cargo check --locked --workspace`、yu-core の全ターゲット・全機能の
Clippy（警告を拒否）、yu-core と yu-playground の全機能のテスト
1,476 件が通過した。前回の原文との標準出力の差は時計を使う 3 本だけだった。

[固定 610 件](outcomes.csv) は型検査失敗 304 件、実行失敗 16 件、成功 290 件。
[失敗 320 件の理由](../module-paths/reasons.csv) は変化なし。型検査失敗の内訳は
Unknown 125、InconsistentTypes 57、Syntax 45、Unsupported 43、
UnboundRoleRow 8、Unhandled 5、Arity と BeforeInitialization 各 4、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous、UnsatisfiedDerive、ModuleLoad 各 1。

## 時間

Linux の CPU 19 で順番を交替し、初回を除く 3 回の中央値を合計した。
[基準版との比較](timing.csv) は双方が型を省略せず検査できた 193 件で
`301c0cfdf` 58.143 ms、今回 51.822 ms。
[直前と同じ Rust 実装との比較](paired.csv) は 306 件で
`6459838ec` 189.546 ms、今回 192.983 ms（+1.8%）。
判定と公開型は一致した。`file_ref_lines_each_update_chain_mock.yu` の原文と
コメント除去版で `Graph::flow` の呼び出しが各 5 回減り、他の制約数は一致した。
Y2 の保存結果と対応する 259 件では
Y3 の推論 144.52 ms、実行 93.69 ms、Y2 の build_poly 68,092.90 ms、
実行 14,747.12 ms。Y2 と Y3 は計測区間が異なる。
