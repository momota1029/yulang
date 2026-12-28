# 単独のスカラー初期化に必要な型

## 前提と核

[計画](plan.md)の対象は `compile::direct` が既に扱う定数の入口と、その非公開の初期化式。
呼び出しがなく、名義型を含まず、先行する値だけを参照する場合に限る。
依存の順序、呼び出しの不在や停止位置の検査、結合した型制約の解決は従来どおり行う。
[宣言](../../../spec/02-declarations.md)の可視性や初期化の規則を変えない。

[Lower.lean](Lower.lean) では入力の上限が全体で、引数の型を結果に転送しない
`Scheme` を、結果の下限 `m` から作る。`offers` はこの型の受理条件、
`apply_lower` は任意の入力への適用が該当する下限を返すこと
（範囲外なら空集合）、`private_lookup` は先頭の公開入口を除いた後の添字の対応を示す。
`Fresh.UnionSpecialize` のモデルに対する補題で、適用条件の判定や Rust の表現との対応は
テストで調べる。`lean/` から次を実行し、3 補題とも公理は `propext` と `Quot.sound`。

```sh
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-initializer-masks/Lower.lean
```

一般の関数は各引数に対する情報も含む `Profile` を保持する。
対象の初期化式は各 `Union` だけを並べ、公開入口 1 件の `Profile` をリンク時に作る。
型の解決と参照はそれぞれ従来どおり線形と定数時間で、式ごとに使う一時領域を減らす。
