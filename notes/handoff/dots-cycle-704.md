# Yulang dot サイクル 704：I-148 の純粋核へ切り替え

開始 2026-12-08T13:26:11.979Z。報告 2026-12-08T14:16:18.332Z（50.11 分）。公開先 work/dots-main。

**I-148 を確認して旧 F′ の作業を打ち切った。** 新しい対象は名前解決済み純粋核の、文面を固定した `Yulang.Goal.main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer`。以後は `goal/` だけで進め、旧 `lean/` は読み取り専用。I-147 で新しい固定や枝を増やさない。旧作業は [来歴](c704/i147-archive.md) に保存。

## 新方式で今回完了したこと

- integration/m1-final e7a8e9689b2114dafbedaffed2b3592f4dc215f0 の独立パッケージを読み込み、Spec・Main・Lake 設定・ツールチェーンの固定 SHA-256 を作業前後で一致確認。変更・公開したのは [Goal/Impl.lean](https://github.com/momota1029/yulang/blob/acd29915b1e2b995d54b0b62f98ebae641b27423/goal/Goal/Impl.lean) と [Goal/Order.lean](https://github.com/momota1029/yulang/blob/acd29915b1e2b995d54b0b62f98ebae641b27423/goal/Goal/Order.lean) の二つだけ（統合元への重ね差分）。
- 実 `infer` の整数・真偽値・unit リテラル分岐が、境界も自由変数も持たない scheme を返す。任意の環境・リテラルで、具体化が一つあり、すべての具体化が宣言的に型付けされる。任意の宣言的 producer 型 out があるなら、返した scheme の基底型が全キャスト表を量化した既定の順序で out 以下。現時点の部分実装ではこの分岐だけが成功する。
- 固定順序の union が join であること、任意のキャスト表で二つの demand の intersection を受け入れることが両 demand の受け入れと同値であることを証明。単一束縛に複数の要求を集める次段の補題。単純な循環拒否を導入していない。

## 残るもの

`Goal/Main.lean:11` の既存 `by sorry` は **1 件のまま**。完全性・主型性の全体証明ではない。非リテラルはまだ暫定的に untypable を返し、宣言的に型付けできる identity と自己適用を実推論では受理できない。これは現実装の未実装部分で、固定命題そのものの反証ではない。次は実構文から変数・ラムダ・適用の極性つき境界を生成し、捕捉する単相変数を共有する両方向の補題を進める。有限型の解の存在判定と全キャスト表の比較を分け、自己適用を対照にする。

指定の小規模 Lake build と直接の厳格検査は終了 0。公開版からの独立再実行で三種の正例と未束縛変数の負例を確認。実 infer は計算可能で `Classical.choice`・`sorryAx` に依存しない。main は未証明なので `sorryAx` に依存する。旧 Lean 全体の Lake／Rust は実行していない。質問ノートなし。使用量の枠は不明。

[検証記録](c704/verification.md) · [次の手順](c704/next.md)
