# 共有する辞書の全 method の検査と実行

2026-12-16。`0f6040f0c`。[統合設計の §6 追補](../../../design/2026-12-15-unified-inference.md)
と [前回の計測](../command/README.md) を参照。

## §6 の適用範囲

[Members.declarations と Members.sound](../../../../lean/Yulang/LinkedMembers.lean)
を追加した。単一の method に限っていた辞書の制約生成、実装の検査、リンクを、
複数の名前を持つ辞書に広げた。実装の名前に過不足や重複がなく、
実装順を変えても、実際の field 選択がその名前の本体を指すことを示した。
同じ辞書の各 method を射影すると、その引数型と潜在行を含めて
`Good` が成立する。利用側全体について従来の量化のまま `SafePrefix` を得る。

[2 method の例](../../../../lean/Yulang/MemberCalls.lean) では、
片方の戻り行を空、もう片方を辞書ごとの関連行にした。両方を使う同じ推論結果に
2 通りの具体化を与え、一方で 9 が返り、他方で操作 7 に 9 が渡ることを確認した。
後者で要求が結果行から消えないことも示した。

未対応の大項目は 4 件で、今回完了した大項目は 0 件。宣言の解決、一般の
role 辞書、一般の payload、Rust の伝播とスキームの対応が残る。
辞書については特に、共有する出力の種類が複数の場合、未使用の impl の全代入に
対する検査、未確定の受け手からの要求の生成と共有が残る。

## 照合

[比較器](../../../../tools/census/Members.lean) は、3 method の宣言順と
本体の順をそれぞれ 6 通り、最初に使う method を 2 通り、最後の method の行を
空または `[ask]` に変える。Lean の `infer` と `run` で計算した値または要求を
CLI の結果と照合した。要求が出た場合は payload に 1 を足して観察した。
公開型はこの観察に基づく `() -> int` または `() -> [ask] int` と照合した。
[144 件](members.csv) 全件が一致した。さらに未使用の本体の欠落、重複、未知の
名前を各宣言順で与えた 18 件では Lean が全件拒否し、CLI がそれぞれ
InconsistentTypes、Duplicate、Unknown を出した。任意の入力での両処理系の
一致や、一般の行推論の一致をこの比較からは導けない。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Command.lean "$PWD/../target/release/yulang"
```

[Lean CI](../../../../.github/workflows/lean.yml) の実行例 13 本も成功。
[前回の比較器](../command/commands.csv) の 28 件は出力一致。
公理監査は Yulang 101,928 宣言、SpecExamples 41 宣言で通過。
`Members.sound` の公理は propext、Classical.choice、Quot.sound。

## 互換性と計測

[原文の実行](raw.md) と [162 件の照合](raw.csv) では Y2 runtime の
128 本中 102 本が型検査成功、91 本が正常実行、72 本が標準出力一致。
負例の診断は 24/28、ファイル内容は 20/20。examples は 34 本中 27 本が
正常実行、23 本が標準出力一致。出力の前回との差は時計を読む 3 本。

[固定 610 件](outcomes.csv) では型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件。全件で成否と診断分類が前回と一致し、[失敗理由](../command/reasons.csv)
にも変更はない。型検査失敗の内訳は Unknown 125、InconsistentTypes 57、
Unsupported 51、Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、
ModuleLoad 3、UnknownDeriveField・AmbiguousImpl・NonExhaustiveCase・
UnresolvedMethod・MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

Rust の実装に変更はなく、再ビルドした CLI の SHA256 は前回と一致した。
[交互計測](timing.csv) は前回と同じ計測用バイナリを使って再実行した。
基準版 `301c0cfdf` と `09691e82d` が共に型を表示できた 193 件で
推論中央値の合計は 54.24 → 61.66 ms、99 件で増加。両言語で測定値のある
257 件は Y3 の推論 153.85 ms、実行 83.43 ms。保存済みの Y2 は
build_poly 67,869.30 ms、実行 14,746.04 ms。測定区間が異なる。
