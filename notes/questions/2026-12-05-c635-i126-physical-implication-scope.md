# I-126 / C635: B の固定命題の括弧を修理してよいか

**遅延案（未承認の間）**：公開済みの `ScopedPhysicalModelBridgeI126635` と
`ScopedWrittenAndPhysicalI126635` を変えず、Lean の反証を保持する。
A の `ScopedWrittenOnlyMultiI126635` は別命題として証明・検証を完了できる。
B の修正版の固定・I-125 への移動は返事を待つ。

**最小の修理案**：B を別名で固定し、モデル対応二箇所だけを
`PhysicalAssignment ... → (Meaning ... ↔ solver.Models ...)` と
`PhysicalAssignment ... → ShapeAnchored ... → (RecoveredTypes ... ↔ solver.Models ...)`
のように括る。公開済みの B は括弧がなく、Lean は前者を
`(PhysicalAssignment ... → Meaning ...) ↔ solver.Models ...` と読む。
これでは、物理端点に対応しない任意のソルバー割当てでも、左辺を真にできる。
命題の制約・スペック・K2・出力の扱い・端点番号の設計を変更する質問ではない。
A の宣言はそのまま再利用し、新しい B と合成する名前だけを新設する。
承認された場合の起点は改めて inbox または質問への返事で確認し、既存の期限を勝手に取り直さない。

**具体例**：元の入れ子 fixture
`my finalized = ({n: loop prepared}).view (rose::one)` は、先頭 head が
`impl Visit ({n: 'a}) rose:` の実ファイル。宣言番号 12 の行に両方の実引数が当たり、
バイト列から書かれた端点と head の二位置を回復できる。その実パケットについて、
元側の割当てを全て `any` にし、問題側の割当ては第 0 位置の実端点を `never`、
その需要端点を `any` とする。元の物理割当てとの一致が成り立たず、
公開版の括弧では左側の含意が真。一方、生成された等式は `any ≤ never` を要求し、
正則モデルでは成り立たない。Lean の
`frozen_physical_model_bridge_refuted635` は、実ファイルで受理結果と書かれた head を
作った上でこの反例を適用する。スロット対応を満たすときのモデル保存補題と、
元バイトから head span を復元する補題は、この反例で否定されない。

この二箇所だけを括弧で直した **別名の固定命題** を作ってよいか。
