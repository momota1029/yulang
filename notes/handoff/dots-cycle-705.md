# Yulang dot サイクル 705：実推論の健全性・成功時の主型性と自己適用

I-148。開始 2026-12-08T15:33:58.161Z、報告 2026-12-08T16:23:59.320Z（50.02 分）。公開先 work/dots-main。固定目標の文は変更していない。

## 実入口で確認したこと

- `λx. x x` は実際の `Impl.infer` から型スキームを返し、そのスキームに `(int & (int -> bool)) -> bool` が入ることをカーネルで確認。旧 smoke の結果は `ok, ok, ok, untypable`。循環だけを理由に拒否しない。
- 関数を引数に取る既知の署名に型を推論した identity を渡すと `bool` の具体化を持つ。また、`(id id) 7` は一度推論した結果を次の関数位置に置いて成功し、実際に返したスキームに `int` が入る。引数位置の型が違う対照も検査した。
- 型引数なしの enum の既存宣言から constructor を読み、payload を順にカリー化する。存在しない family/tag や引数違いは負対照。`complete_on_constructor` は任意の環境・family・tag で、この constructor 式の宣言的な型が一つでもある場合に実入口が成功することを示す。
- 実装は成功判定に用いる具体化を内部で作ったあと、返却する全制約を検査してからスキームを返す。型引数付きの型コンストラクタ、不変区間、エフェクトには広げていない。

## 固定定理に対して何が証明できたか

1. [`Impl.implemented_returns_are_sound`](https://github.com/momota1029/yulang/blob/c6bb06cac157464537c6146a399f9f4535b33770/goal/Goal/Impl.lean#L170)：任意の環境・式・スキームで、実際に成功した返却は具体化が一つ以上あり、そのすべてを同じ環境の独立な宣言的規則で型付けできる。固定 `Sound` そのもの。
2. [`ApplyPrincipal.returned_is_principal`](https://github.com/momota1029/yulang/blob/c6bb06cac157464537c6146a399f9f4535b33770/goal/Goal/ApplyPrincipal.lean#L209)：任意の成功した返却に対し、同じ式の任意の宣言的な型の下に、その同じスキームの具体化がある。比較は固定の全キャスト表の Subtype。`principal_if_complete` は、もし今の入口の固定 `Complete` が示せれば固定 `Principal` まで従うことを証明する。
3. `LexicalScope.generate_of_scoped`・`LexicalLocality.emit_locality`・`LexicalCoverage.lexical_packet_covers`：変数・リテラル・ラムダ・適用の構文幅から、名前が届く任意の式について閉じた制約スキームを生成できる。隣り合う部分式の割当てをスロットを混ぜず合わせられ、任意の宣言的型が生成スキームの具体化の上にある。候補探索の成功はここからは従わない。
4. `CastExtension.parameter_check_iff` と `GroundCheck.accepts_iff`：局所パラメータの需要を通す別経路は、直接の全キャスト保証に戻せる。閉じた producer/demand の空キャスト表での検査には構造的な完全判定を実装。別の `SubtypeWitness.check_sound` は全キャスト順序についての十分条件で、完全判定とは主張しない。

## 残っている義務

[`record_gap`](https://github.com/momota1029/yulang/blob/c6bb06cac157464537c6146a399f9f4535b33770/goal/Goal/ChecksC705.lean#L175) と `current_entry_is_not_complete` は、現在は `record []` が固定規則で型付け可能なのに入口が `untypable` を返すことを示す。これは現行実装の完全性が未達である具体的な証拠で、固定目標が任意の実装で不可能だという反証ではない。レコード covariance と正の射影は補助証明までで、レコード literal、フィールドを使う実推論、`my`、`case` の全規則は未実装。一般の有限解の決定も未完。

- 固定の `main` は **既存の `sorry` が一件、Goal/Main.lean:11 に残る**。文を弱めたり分けたり、新たに固定したりしていない。
- 旧 `lean/`・Rust・パーサ・`Effects.lean` に変更なし。旧 Lean 全体の build と Yulang2 実機照合はしていない。
- [次の手順](c705/next.md)。owner 判断を要する質問なし。使用量の枠は不明。

## 検証・反映

- code 固定: `c6bb06cac157464537c6146a399f9f4535b33770`、起点: `e7a8e9689b2114dafbedaffed2b3592f4dc215f0`。起点に `work/dots-main` の `goal/Goal/` 差分を重ねて再現する。変更 Lean ソースは18ファイル。作業枝で固定された全26ソース・設定 Git blob を空のビルドから読み戻して照合した。
- 公式 Lean 4.35.0 にて、`cd goal && lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke Goal.ApplyPrincipal Goal.CastExtension Goal.ChecksC705 Goal.GroundCheck Goal.PolarView Goal.SubtypeWitness Goal.MonomorphicCtor Goal.RecordOrder Goal.Lexical Goal.LexicalWitness Goal.LexicalScope Goal.LexicalLocality Goal.LexicalCoverage` 相当の対象ビルドは23ジョブ、終了 0。 `lake env lean --trust=0 -DwarningAsError=true Goal/<対象>.lean` の直接確認は 22 ファイル、終了 0。追加で `Goal/Order.lean` と公開定理の利用側、重複ラベルの正・負例を別の厳格検査で確認した。
- `#guard` 27 件と既存の4実行対照。`#print axioms Yulang.Goal.Impl.infer`: `propext, Quot.sound`（計算可能、選択公理・`sorryAx` なし）。`#print axioms Yulang.Goal.main`: `propext, sorryAx, Quot.sound`。補助証明に使う公理は標準3つに限る。Spec の依存閉包は公式ツールチェーンの653モジュール。
- 固定文面と実測 SHA-256（作業前・作業後・固定版の照合で一致）:

```lean
theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer := by sorry
```

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  Goal/Spec.lean
34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  Goal/Main.lean
f3c48418ad40260650ff678dbd4c37d8c5c8c15389a73bf221cc38644c133713  lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
```

[独立読み戻しの完全な検証出力](c705/verification.txt) · [照合ソースと設定の blob 一覧](c705/blobs.txt)
