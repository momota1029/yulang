# 蓄積値専用の保存先と一般の変数を分ける

範囲ループを最新の実装に合わせた検証で、既存の
[型変換の回帰](../../../crates/yu-core/tests/script_casts.rs) 2 件が失敗した。
`a_mixed_value_is_refused_where_its_member_is_unknown` と
`closure_list_choice_does_not_enable_unchecked_uses` は、異なる型が到達する式を
そのまま一般の可変変数に入れる場合を含む。変更なしの `09cd6eb06d` は
63 件すべて通過、`477ba98802` では 61 件通過、同じ 2 件が失敗した。
範囲ループの差分を外した状態でこの差を再現した。

[蓄積値のモデル](../../../lean/Yulang/FoldChoice.lean)の `tagged_private` は
捕捉済みの初期値を独立したレジスタに保存して、そこだけに更新を行う。
元のレジスタと保存先が異なることなどを仮定する。
Lean 4.35.0、`--trust=0` で再検査し、公理は `propext`、`Classical.choice`、
`Quot.sound`。一般の参照の型判定や VM の保存先の割り当ては定理の範囲外。

[スナップショット](../../../crates/yu-core/src/effect/nominal/syntax/script/registers.rs)
の再帰と読み書きの順序は共有する。既に選んだ異種の値から専用の保存先を新たに
確保する処理だけを [fold の初期化](../../../crates/yu-core/src/effect/nominal/syntax/script/fold.rs)
に限定する。積の内側も同じ規則で処理する。一般の参照には従来の保存形式の検査が残る。
ループの各ステップで行う計算、捕捉済みの読み出し、代入時の変換、テストの期待値は変えていない。

```bash
cargo test --locked -p yu-core --features syntax,pdf --test script_casts
cargo test --locked -p yu-core --features syntax,pdf --test script_casts --test script_choice \
  --test script_lists --test script_reference_annotations --no-fail-fast -- --test-threads=2
```

修正だけを `477ba98802` に加えた場合にも、上記 4 スイートは 324 件すべて通過。
[fold の回帰](../../../crates/yu-core/tests/script_lists/choice_folds.rs)には
空列、効果、段階適用、入れ子の構築子、積の同時更新を含む。
