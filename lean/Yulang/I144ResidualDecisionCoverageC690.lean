import Yulang.I144ResidualCoverageC690

/-! A syntax-only sufficient condition for total finite-valuation
validation. It is stated on internal IR, not used in defining F.
Unsupported numeric observations never become false merely because
the evaluator did not know them. -/
namespace Yulang.I144.C690.ResidualDecisionCoverage
open ResidualComposition (IR)
open FamilyComposition (Code)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C689
open BaseUnionCode (Mask)

inductive ConstantCode : Code n → Prop where
  | literal (b : Inference.Base) : ConstantCode (.literal b)
  | union : ConstantCode a → ConstantCode b → ConstantCode (.union a b)

inductive Primitive : IR n → Prop where
  | ready : ConstantCode a → Primitive (.ready a)
  | branch : Primitive a → Primitive b → Primitive (.branch a b)
  | call (cap : OuterSymbolic.Signature n) (a : IR n) : Primitive (.call cap a)

inductive Groundable : IR n → Prop where
  | ready (a : Code n) : Groundable (.ready a)
  | pair : Groundable a → Groundable b → Groundable (.pair a b)
  | variant (l : Nat) : Groundable a → Groundable (.variant l a)
  | branch : Groundable a → Groundable b → Groundable (.branch a b)
  | callWithPrimitive (cap : OuterSymbolic.Signature n) :
      Groundable a → Primitive a → Groundable (.call cap a)
  | callWithEffect (cap : OuterSymbolic.Signature n) :
      ResidualGate.immediatePure a = false → Groundable (.call cap a)

theorem known_canonical (bs : List Inference.Base) :
    FiniteUnionReduction.read (BaseUnionOrder.term bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons a tail ih => simp [BaseUnionOrder.term,FiniteUnionReduction.read,ih]

theorem constant_read (code : Code n) (c : ConstantCode code) :
    ∃ t bs, FiniteApplication.constant code = some t ∧ FiniteUnionReduction.read t = some bs := by
  induction c with
  | literal b => exact ⟨.base b,[b],rfl,rfl⟩
  | union _ _ il ir =>
    obtain ⟨t,bs,p,q⟩ := il
    obtain ⟨u,cs,r,s⟩ := ir
    exact ⟨.union t u,bs++cs,by simp [FiniteApplication.constant,p,r],
      by simp [FiniteUnionReduction.read,q,s]⟩

theorem primitive_read (v : Fin n → Mask) (ir : IR n) (h : Primitive ir) :
    ∃ t bs, ResidualGate.primitive v ir = some t ∧ FiniteUnionReduction.read t = some bs := by
  induction h with
  | ready h => exact constant_read _ h
  | branch _ _ ia ib =>
    obtain ⟨t,bs,p,q⟩ := ia
    obtain ⟨u,cs,r,s⟩ := ib
    exact ⟨.union t u,bs++cs,by simp [ResidualGate.primitive,p,r],
      by simp [FiniteUnionReduction.read,q,s]⟩
  | call cap a =>
    exact ⟨(v cap.result).term,(v cap.result).items,rfl,known_canonical _⟩

theorem fully_grounded (v : Fin n → Mask) (ir : IR n) (h : Groundable ir) :
    ∃ p, ResidualGate.test v ir = some p := by
  induction h with
  | ready a => exact ⟨_,rfl⟩
  | pair _ _ il ir =>
    obtain ⟨p,first⟩ := il
    obtain ⟨q,second⟩ := ir
    simp [ResidualGate.test,first,second]
  | branch _ _ il ir =>
    obtain ⟨p,first⟩ := il
    obtain ⟨q,second⟩ := ir
    simp [ResidualGate.test,first,second]
  | variant label _ ih =>
    obtain ⟨p,hit⟩ := ih
    simp [ResidualGate.test,hit]
  | @callWithPrimitive a cap grounded vals ih =>
    cases r : ResidualGate.immediatePure a with
    | false => simp [ResidualGate.test,r]
    | true =>
      obtain ⟨q,ret⟩ := ih
      obtain ⟨t,bs,known,parsed⟩ := primitive_read v a vals
      have decided : FiniteUnionReduction.compare t (v cap.parameter).term =
          some (bs.all (fun b => decide (b ∈ (v cap.parameter).items))) := by
        simp [FiniteUnionReduction.compare,parsed,Mask.term,known_canonical]
      unfold ResidualGate.test
      split
      · rw [ret]
        dsimp only
        split
        · rename_i none failed
          rw [known] at failed
          contradiction
        · rename_i t2 same
          obtain rfl := Option.some.inj (same.symm.trans known)
          split
          · rename_i none failed
            rw [decided] at failed
            contradiction
          · exact ⟨_,rfl⟩
      · rename_i denied
        exact False.elim (denied r)
  | callWithEffect _ pure => simp [ResidualGate.test,pure]

end Yulang.I144.C690.ResidualDecisionCoverage
