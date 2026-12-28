# 単独の代入で先行するレジスタを読む

[計画](plan.md)の対象は、検査済みのイメージを `group_selections` で準備する際に
単独の代入となったもの。読み取りの入力 `src` は出力 `dst` より必ず小さい。
[Rust の実装](../../../crates/yu-core/src/recursive/branch/vm/select.rs)では、
生きている側の値をタグなしと確認し、出力の通知が受理された後で元の状態を退避する。
その後に出力位置でレジスタ列を分け、手前の列から既存の `copy_scalar` で転送する。
同一番号への書き込み、リスト、継続、タグ付きの値を扱う一般の転送処理を
この代入ごとに再び呼ぶ必要がない。実行イメージ中のリテラルの読み方は変わらない。

[Prefix.lean](Prefix.lean) の `earlier` は、入力が出力より前なら、
既存の `DeferredRegisters.transfer` とこの書き込みを同一視できることを示す。
`run_prefix` は同じ仮定と有効な保存状態の下で、その後のイベントを含む実行結果を
全体のスナップショットとの比較で示す。`lean/` から次を実行した。
使用公理はそれぞれ `propext` と `Quot.sound`。通知や型の検査、Rust の値とモデルの
対応はテストの範囲で確認した。

```sh
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-direct-assign/Prefix.lean
```
