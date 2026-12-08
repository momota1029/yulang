# C704 の旧 I-147 来歴（作業終了・I-148 に引継がない）

新指示を確認する前に固定・公開したピン ccf49bb05007e7872ad0828397ca40eeb6851f76。旧証明コード e77563e65c79973d040b067ca04789dc28cf8989。固定入口と命題は以後編集せず、成果は来歴としてのみ残す。

[旧固定仕様・入口](https://github.com/momota1029/yulang/blob/e77563e65c79973d040b067ca04789dc28cf8989/notes/design/2026-12-08-c704-frozen-boundary.md) と [固定三命題の証明](https://github.com/momota1029/yulang/blob/e77563e65c79973d040b067ca04789dc28cf8989/lean/Yulang/I147FrozenCoverageProofsC704.lean)：対象 F′ の完全性・正確さと主型性、全許容入力の拒否の健全性。I-148 の目標とは別。任意の許容 p と中心割当て v・結果 out を固定の対象とし、主型性にはどれか一つの宣言的型の存在だけを仮定する。任意の実返却が同じ公開検査の成功から包装されることも独立に証明した。

同じ入口で both、echo、strip、strip2、send、C693 捕捉 record、C692 多相値、注釈付き run、one、field、branchPair、recordChoice、polyId が各一つ返る。badCallee、unusedBadClosure、illTypedBranch は証明つき拒否。通常に型付けできる outwardCapture、C694 不変 pair、C695 入れ子は元の残余を保持した。追加の表・binder 改変を別 consumer から検査。Rust 全体の主張はない。

Lean focused 公開版再計算で 22 モジュール、9 監査、92 標準公理照会、34 blob 照合、別 consumer は終了 0。新しい読戻しや入口の追加はここで打ち切り。C699 補助監査の C703 修正は別に 25 件を再検証。C702 の負例の該当抜粋は終了 0。
C702 Negative.lean の変更なし原本は補助定理の推論引数で失敗。次の局所修正を付けたコピーのみ全体が終了 0（7 公理照会）。監督側には書き込んでいない。

```diff
--- a/notes/design/supervisor-audit-2026-12-08-c702/Negative.lean
+++ b/notes/design/supervisor-audit-2026-12-08-c702/Negative.lean
@@ -167,7 +167,7 @@
 /-- The C701 positive and signed trials both reach the checker and emit
     the same untypable precise pair, even with an additional domain meet. -/
 theorem positiveAndSignedEmitUntypableInstance :
-    ∃ rd, positiveReadback bad = some rd ∧ signedReadback bad = some rd ∧
+    ∃ rd, positiveReadback (n := 1) bad = some rd ∧ signedReadback (n := 1) bad = some rd ∧
       ∃ ρ out, rd.Up 1 ρ out ∧ ¬ Declarative bad out := by
   have positive : positiveTrial (n := 1) bad = some strengthenedDomain := rfl
   have signed : signedDraft (n := 1) bad = some strengthenedDomain := rfl
@@ -179,7 +179,14 @@
   · simp [positiveReadback, positive, shown]
   · simp [signedReadback, signed, shown]
   · exact ((checked_contract _ _ _ shown).2.2 _ _ _).mpr (comp_refl _)
-  · exact badHasNoPreciseInnerPair _ (ρ (.site 0)) _ _
+  · let result := ρ (.site 0)
+    let cap := ρ .argument
+    let formal : Computation := (.inter cap.1
+      (.inter (Core.PresenceGeneration.Comp.arrow Common.model (scalar .unit) result) .top),cap.2)
+    change ¬ Declarative bad (fnValue formal
+      (Common.pair (Common.pair (.base .int) (.base .bool)) result.1,
+        Common.rowJoin cap.2 result.2) rowEmpty)
+    exact badHasNoPreciseInnerPair formal result (Common.rowJoin cap.2 result.2) rowEmpty
 
 #guard
   (unifiedDisplay (Program.ground (n := 1) bad)).isNone &&
```

