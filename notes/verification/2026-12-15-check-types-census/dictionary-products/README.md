# 辞書の本体で積を送受信する核の検証（2026-12-17）

対象は Lean `73906fe4a` と Rust `fba110fa6`。今回の変更は Lean と照合器、記録に限る。
[§6 追補](../../../design/2026-12-15-unified-inference.md) に核と前提を記した。

## 証明と照合

`ProductPackets.integrated` は変換する辞書の本体と利用側を同じ推論と実行に接続する。
`client_ports` と `linked_ports` は各環境に実際に入った関数を特定し、`dispatch` は
変換した要求のコード生成と計算木の一致を示す。Lean のビルド、CI の実行例 13 本、
公理監査（Yulang 105,310 宣言、SpecExamples 41 宣言）が成功した。
`dispatch` の公理は `propext` と `Quot.sound`、ほかの三定理はこれに `Classical.choice` が加わる。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ProductOperations.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/RecursiveForwarding.lean "$PWD/../target/release/yulang"
```

[照合器](../../../../tools/census/ProductOperations.lean) の `checkMethods` は
`wrap 'a` の実装が `'a` の辞書を呼び、得た値と引数の積 `(23, 2)` を `echo::ask` に送る。
捕捉する場所を実装の内外で変え、同じ積で再開する。次の `echo::done` にその積が届き、
左で再開すれば 23、右なら 2 を得る。4 本の公開型を以下と照合した。

```text
go: 'a -> ['e] 'b where 'a: Send(value = 'b, effects = 'e)
```

各ソースに対し、Lean で操作表の並びを 2 通り、実装を再帰群に置くかを 2 通りに変え、
全 16 通りで実行結果が一致した。再帰群の例は束縛位置を変えるもので、自己呼び出しはしない。
未使用の実装で必要な操作を一つずつ抜く 8 通りを核が拒否した。従来の
[積 20 件](../product-operations/products.csv) と [転送 24 件](../recursive-forwarding/callbacks.csv)
も再実行し、出力は記録と一致した。

照合では単一フィールドをその値で表し、辞書要求と具体化を Lean 側で構成した。
Rust の公開型検査は期待文字列との照合で、例について `Instance` の成立までは検査していない。
関連型自体を `type value = (int, int)` にした試行は `Unsupported(TypeExpression)`、
`our b.send () = …` とした試行は `Unsupported(Pattern)`。今回使った関連型と引数はともに `int`。
§6 の未対応は宣言の一般的な解決、一般の role 辞書、一般の payload、Rust の伝播と
スキームの対応の 4 項目が残る。辞書と積が重なる部分を拡張した。

## 実行と計測

[原文の手順](../../../../tools/census/raw_runs.md) に従い、Y2 の保存済み参照出力を使い、
一時領域を分離して [再計測](raw.md) した。runtime は 128 件中 91 件、examples は 34 件中
29 件が正常終了し、標準出力一致はそれぞれ 72 件、25 件。負例の診断一致は 24/28。
[前回の差分](../recursive-forwarding/differences.md) と各入力の成否は同じ。
`yumark_lowering_plain_text_poc` は引用式を読み、今は `use std::text::yumark::*` で停止する。
現行の examples 48 本と playground 11 本は release CLI の `check --types-full` と
`run --print-roots --host native` に成功し、公開型の欠落はない。
ファイル編集例では出力先を含むディレクトリを一時領域に複製した。Wasm は今回未計測。

以下の集計と時間は 2026-12-17 の実測値である。[固定 610 件の表](outcomes.csv)では、
2026-12-26 に `spec/06-roles__L505.yu` の期待値だけを更新した。
抜粋には [§6.5](../../../../spec/06-roles.md) の変換元 `path_err` の宣言がないため、
宣言位置で `Unknown("path_err")` となる。更新前のこの入力の推論時間は 27,557 ns、
実行時間は 4,165 ns であった。検査で止まる入力のため、更新後の両欄は空欄とした。

当時の固定 610 件は型検査成功 312、実行成功 296、実行失敗 16。
型検査失敗 298 の内訳は Unknown 127、InconsistentTypes 57、Syntax 43、Unsupported 39、
UnboundRoleRow 8、Arity 4、BeforeInitialization 4、Unhandled 3、UnknownDeriveField、
AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、Ambiguous、
UnsatisfiedDerive、ModuleLoad 各 1。[前回の理由](../recursive-forwarding/reasons.csv) を
今回の診断と照合し、`spec/04-types__L143.yu` の成功、上記 Yumark の原文と use 除去版、
`spec/03b-patterns__L175.yu` の診断変更を反映した。基準版からの公開型の改善は 10 入力
12 箇所。基準版が受理した負例のうち derives 2 件と from なしのエラー変換 1 件は既定の診断を確認した。

[時間の手順](../../../../tools/census/runs.md) で CPU 19 に固定し、入力ごとの 3 回の中央値を合計した。
基準版 `301c0cfdf` と両方で型検査成功かつ型の欠落がない 193 件の推論は
58.477 → 46.997 ms。今回の型検査成功 312 件で推論 158.951 ms。
正常終了し [Y2 保存値](../recursive-forwarding/outcomes.csv) が揃う 264 件の Y3 推論は
141.933 ms、実行 84.463 ms。Y2 の build_poly は 74,224.400 ms、実行 14,757.864 ms。
Y2 と Y3 では計測範囲が異なる。今回の証明による速度の変化を測ったものではない。
