import Goal.ChecksC705
import Goal.TaggedCaseChecksC709
import Goal.InlineChecksC709
import Goal.SharedSourceChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.OpenCaptureCaseC709

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open TaggedCaseChecksC709

def value : Expr := .lam (.caseE (.var 1) bothTags)
def source : Expr := .lam (.letE value (.app (.var 0) (.lit .unit)))

theorem saved_value_has_a_type :
    LocalTyping env.enums [.parameter (.nominal 0)] value (Ty.arrow (p := .producer) .any desiredOutput) := by
  apply LocalTyping.lam
  have seen : BindingTyping env.enums (.parameter (.nominal 0)) (Ty.nominal 0 : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (Ty.nominal 0 : MonoTy))
  have exactHead : LocalTyping env.enums [.parameter .any,.parameter (.nominal 0)] (.var 1)
      (Ty.nominal 0 : MonoTy) :=
    LocalTyping.var rfl seen
  apply ClosedCase.localTypingOfArms env _ (.var 1) 0 bothTags desiredOutput rfl exactHead
  refine ArmsTyping.cons (locals := [.unit]) ⟨rfl,dataType,[.unit],rfl,rfl,rfl,rfl⟩ ?_ ?_
  · exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).1)
  · refine ArmsTyping.cons (locals := [.bool]) ⟨rfl,dataType,[.bool],rfl,rfl,rfl,rfl⟩ ?_ ArmsTyping.nil
    exact LocalTyping.subsume (LocalTyping.var rfl BindingTyping.mono)
      (fun c d test => ((Order.accepts_union_iff c .unit .bool d).mp test).2)

theorem original_expression_is_typed : Typing env source (.arrow (.nominal 0) desiredOutput) := by
  apply LocalTyping.lam
  exact LocalTyping.letValue rfl saved_value_has_a_type
    (LocalTyping.app (input := .any) (LocalTyping.var rfl (BindingTyping.poly saved_value_has_a_type))
      (LocalTyping.check (LocalTyping.lit (value := .unit)) (FunctionOrder.acceptsAny _ _)))

/-- The concrete copies still have independently verified legacy
witnesses. Use the public route theorem rather than reducing every
new exact search in the executable to a constructor by conversion. -/
private theorem actual_from_checked_copy (body : Expr)
    (checks : (SharedSourceChecksC711.raw env (InlineGuard.under env.locals.length (.lam body))).any
      (fun s => LexicalWitness.verifies s (LexicalWitness.proposal s)) = true) :
    ∃ result, Impl.infer env (.lam body) = .ok result := by
  let term := InlineGuard.under env.locals.length (.lam body)
  change (SharedSourceChecksC711.raw env term).any
    (fun s => LexicalWitness.verifies s (LexicalWitness.proposal s)) = true at checks
  cases built : MixedMono.emit (n := MixedMono.bodyWidth env term)
      env (MixedMono.bank env term) [] 0 term with
  | none => simp [SharedSourceChecksC711.raw,built] at checks
  | some p =>
    by_cases empty : p.needs = []
    · let scheme : Scheme := ⟨MixedMono.bodyWidth env term,p.bounds,p.body⟩
      have good : LexicalWitness.verifies scheme (LexicalWitness.proposal scheme) = true := by
        simpa [SharedSourceChecksC711.raw,built,empty,scheme] using checks
      have passed : MixedMono.runLexical env term = some scheme := by
        have witness := LexicalWitness.first_proposal_accepts scheme good
        simp [MixedMono.runLexical,built,empty,scheme] at witness ⊢
        exact witness
      obtain ⟨result,ready⟩ := AliasRoutes.lexical_succeeds_after_copied_lambda env body scheme passed
      cases earlier : Impl.inferFast env (.lam body) with
      | ok s => exact ⟨s,Impl.keepBase env _ _ (by simp [Impl.inferBase,earlier])⟩
      | error why => exact ⟨result,Impl.keepBase env _ _ (by simp [Impl.inferBase,earlier,ready])⟩
    · simp [SharedSourceChecksC711.raw,built,empty] at checks

theorem captured_tagged_value_reaches_actual_infer :
    ∃ scheme, Impl.infer env source = .ok scheme :=
  actual_from_checked_copy _ rfl

theorem returned_tagged_value_covers_all_types :
    ∃ scheme, Impl.infer env source = .ok scheme ∧
      ∀ t, Typing env source t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨scheme,got⟩ := captured_tagged_value_reaches_actual_infer
  exact ⟨scheme,got,ApplyPrincipal.returned_is_principal env _ _ got⟩

def usedInsideTags : Expr := .lam (.letE value (.caseE (.var 1)
  [(.ctor 0 0 1,.app (.var 1) (.var 0)),(.ctor 0 1 1,.app (.var 1) (.var 0))]))

theorem arm_internal_read_has_original_typing :
    Typing env usedInsideTags (.arrow (.nominal 0) desiredOutput) := by
  apply LocalTyping.lam
  refine LocalTyping.letValue rfl saved_value_has_a_type ?_
  have sees : BindingTyping env.enums (.parameter (.nominal 0)) (Ty.nominal 0 : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (Ty.nominal 0 : MonoTy))
  apply ClosedCase.localTypingOfArms env _ (.var 1) 0 _ desiredOutput rfl (LocalTyping.var rfl sees)
  refine ArmsTyping.cons (locals := [.unit]) ⟨rfl,dataType,[.unit],rfl,rfl,rfl,rfl⟩ ?_ ?_
  · exact LocalTyping.app (input := .any) (LocalTyping.var rfl (BindingTyping.poly saved_value_has_a_type))
      (LocalTyping.check (LocalTyping.var rfl BindingTyping.mono : LocalTyping env.enums _ (.var 0) (Ty.unit : MonoTy))
        (FunctionOrder.acceptsAny _ _))
  · refine ArmsTyping.cons (locals := [.bool]) ⟨rfl,dataType,[.bool],rfl,rfl,rfl,rfl⟩ ?_ ArmsTyping.nil
    exact LocalTyping.app (input := .any) (LocalTyping.var rfl (BindingTyping.poly saved_value_has_a_type))
      (LocalTyping.check (LocalTyping.var rfl BindingTyping.mono : LocalTyping env.enums _ (.var 0) (Ty.bool : MonoTy))
        (FunctionOrder.acceptsAny _ _))

theorem reads_in_tagged_arms_are_accepted :
    ∃ scheme, Impl.infer env usedInsideTags = .ok scheme :=
  actual_from_checked_copy _ rfl

theorem original_arm_types_are_covered :
    ∃ scheme, Impl.infer env usedInsideTags = .ok scheme ∧
      ∀ t, Typing env usedInsideTags t → ∃ u, scheme.Instance u ∧ Subtype u t := by
  obtain ⟨s,editor⟩ := reads_in_tagged_arms_are_accepted
  exact ⟨s,editor,ApplyPrincipal.returned_is_principal env _ s editor⟩

private def twoBinders : Env := ⟨[],[⟨[[.unit,.bool],[]]⟩]⟩
private def twoPayloadReads : Expr :=
  .lam (.letE (.lam (.app (.lam (.var 0)) (.var 1)))
    (.caseE (.var 1) [(.ctor 0 0 2,.app (.var 2) (.var 0)),(.ctor 0 1 0,.app (.var 0) (.lit .unit))]))

theorem copy_can_cross_zero_and_two_payload_binders :
    ∃ s, Impl.infer twoBinders twoPayloadReads = .ok s := by
  exact ChecksC705.result_exists (by decide +kernel)

end Yulang.Goal.OpenCaptureCaseC709
