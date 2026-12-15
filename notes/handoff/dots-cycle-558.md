# C558 / I-109：固定した有限 GD₁ を閉じた

この周に閉じた段: **GD₁ の固定断片のみ**（第 2 周）。[設計](../design/dots-cycle-558-gd1-checker.md)・[証明](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74GD1Positive558.lean)。C557 の `GD1FixedGoal` を変更せず、`fixed_GD1_goal_holds558 : GD1FixedGoal` を証明した。

## 何を証明したか

- `verifyPositive558` の入力は実ソースから得た有限 SourceBundle、元宣言、元の有限 wire。正の true は、同じ宣言オブジェクト・全 where の元 ordinal・正確な捕捉 support、固定の文法と出力無しの範囲、既存の独立 `DeclarationReady` をすべて保証する。その固定断片で Ready な元宣言には受理される wire が存在する。既存準備表やソルバへの組み込みは行わない。
- 型専用の named app/変数という**書かれた外側**の構文の下では、捕捉後の数え上げは、元の数え上げへの、正規化済み成功値の encoding の代入に一致する。捕捉値自体は任意の Pattern（record・variant・join も可）。元変数ごとの出現の有限和と既存のサイズ式によって、一つの静的比較から全 capture の厳密縮小と全変数の出現数の上限を証明した。
- `verifyBadCapture558` は元の実 ordinal と正確な有限表を読み、同じ元の二式の置換後の縮小破れを見つける。元の有限反例と iff で、出れば Ready でない。その反例が無い理由や正証明書が無い理由から、言語の宣言時拒否を出さない。
- これは C557 の範囲だけ。任意の written record・variant・join や関連出力を含む全 GD、G04Entry、元 SourceLedger、G07/G08、G03b は未着手。I-108 の端点分解と K2 の実グラフ・unused の扱いを保持し、モデル別対全モデル共通の戻りは決めない。

## 実行と監査

- 実開始 2026-12-01T10:31:11.194Z、封印操作 2026-12-01T11:21:17.657Z。integration 0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714、I-109 inbox 36b2494192f2ea370f261d712f02599f9d6f04dd、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、開始 work 2ce34ed949487a4ee6464766701906f6fd168aca。固定 Prop source 5adf620286a9d98cfa5062e7ccde235588300f61 は不変。C557 の既存 import closure 3,789 ソースの照合を引き継いで、同じ byte の .olean を再利用した。
- Lean 4.35.0。固定 leaf と新規 4 ファイルを実際に `--trust=0 -DwarningAsError=true` で個別にコンパイル、すべて 0。専用監査も 0。公開 Git バイトを再取得した別パスから、同じ 5 ファイルと専用監査を厳格検証し、すべて 0。公理出力は初回と一致。
- 専用監査 24 名は `propext`、`Quot.sound`、必要な宣言では標準の `Classical.choice` の範囲のみ。例は 20（decide による証明 18、計算 guard 2）。正の多節、同 ID 別元、誤った ordinal・support、関連する arity／scope、fallback だけの名前、置換前に小さく見えても late capture で同じ variant の腕が潰れる場合と対照を含む。合成有限ソースであり、旧実機の互換動作を示さない。
- 成果公開 aba8fa2a3c76bb623186a36fd9b372d68639d198、集約 Audit の一行の追記 7e128f7f559dc2e890950c3e102f6286a97fa26e。既存 Lean は集約 import 4 行と集約 Audit の公理照会 1 行の追加だけ、新規専用 Audit 1 ファイル。全体 Lake、全体 gate、Rust、Yulang2 の実機は未実行。使用枠は不明。
- 心拍 0 2228f877c825eecc2df66d332ebc2ba5f26d0e14; 10 ba745448259f4da116226960ce21247c42691e46; 20 859ad484fef81e0838ad073b17a0b32572abfc22; 30 36823f8e4df5a848fc1a8891cdc922426d6fed23; 40 ccca1a69a9d97877cfd9814ac81a8cec1e245ee6; 50 88ef7306dc069c73f5da159eebcdb187045b566f。

```text
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.verify_bad_capture_exact558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.original_bad_capture_refutes_ready558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.verify_bad_capture_section558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.occurrence_after_subst_term558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.occurrence_after_subst_args558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_count_term_after_capture558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_count_args_after_capture558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.smaller_stable_on_written_type_args558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_type_descent_check_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.named_type_constructor_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.named_output_free_role_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_type_pattern_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_type_args_exact558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.raw_finite_shell_exact558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.original_positive_wire_exact558' depends on axioms: [propext]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.output_free_signature_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.output_free_lexical_exact558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.check_plain_pattern_arity_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.check_plain_args_arity_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.output_free_body_arities_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.written_declaration_descent_exact558' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.verify_positive_exact558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.verify_positive_complete558' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557.fixed_GD1_goal_holds558' depends on axioms: [propext, Quot.sound]
```

## 次

最新の権威を読み直し、I-109 がそのままなら C559 は承認された次段 G04Entry の目標を固定する周。GD₁ を全言語の GD と言い換えず、G04Entry の固定週に証明や次の段へ進まない。
