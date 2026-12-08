import Yulang.I144ResidualCompositionC690

/-! Universal symbolic residuals become decidable on this finite
primitive vocabulary when the argument values have declared primitive
readback. All immediately performed effects are checked separately.
Unsupported terms stay pending even when a sibling constraint closes. -/
namespace Yulang.I144.C690.ResidualGate
open Common (Ty Row rowLe rowJoin rowEmpty)
open Core.PresenceGeneration (TyTerm Comp)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure)
open ResidualComposition (IR)
open BaseUnionCode (Mask)
open FiniteApplication (valuation)

private theorem row_join_pure (a b : Row) :
    rowLe (rowJoin a b) rowEmpty ↔ rowLe a rowEmpty ∧ rowLe b rowEmpty :=
  ⟨fun h => ⟨fun p ha => h p (Or.inl ha),fun p hb => h p (Or.inr hb)⟩,
    fun ⟨l,r⟩ p h => h.elim (l p) (r p)⟩

theorem ready_is_pure (v : Fin n → Ty) (code : FamilyComposition.Code n) :
    rowLe (code.read v).2 rowEmpty := by
  induction code with
  | literal | emptyRecord | imported => exact Common.rowEmpty_le _
  | pair a b l r | union a b l r => exact (row_join_pure (a.read v).2 (b.read v).2).mpr ⟨l,r⟩
  | variant _ _ h => exact h

def immediatePure : IR n → Bool
  | .ready _ => true
  | .pair a b | .branch a b => immediatePure a && immediatePure b
  | .variant _ a => immediatePure a
  | .call _ _ => false

theorem immediate_exact (v : Fin n → Ty) (ir : IR n) :
    rowLe (ir.read v).2 rowEmpty ↔ immediatePure ir = true := by
  induction ir with
  | ready code => exact ⟨fun _ => rfl,fun _ => ready_is_pure v code⟩
  | pair a b l r | branch a b l r =>
    exact (row_join_pure (a.read v).2 (b.read v).2).trans <|
      (and_congr l r).trans Bool.and_eq_true_iff.symm
  | variant _ _ h => exact h
  | call a b =>
    constructor
    · intro h
      have witness : (Yulang.I143.C680.FreeAxisFamily.row (a.interpret v).effect.declaration)
          ((a.interpret v).effect.declaration,[0]) :=
        ⟨Directed.raw (n := 1) _,List.mem_cons_self,rfl⟩
      exact False.elim (h _ (Or.inr witness))
    · intro off; cases off

def primitive (v : Fin n → Mask) : IR n → Option (TyTerm Empty)
  | .ready code => FiniteApplication.constant code
  | .branch a b => do return .union (← primitive v a) (← primitive v b)
  | .call c _ => some (v c.result).term
  | _ => none

theorem primitive_eval (v : Fin n → Mask) (ir : IR n) (t : TyTerm Empty)
    (found : primitive v ir = some t) :
    (ir.read (valuation v)).1 = t.eval Common.model Empty.elim := by
  induction ir generalizing t with
  | ready code =>
    exact congrArg Prod.fst (FiniteApplication.constant_eval code t found (valuation v))
  | branch a b ia ib =>
    cases ar : primitive v a with
    | none => simp [primitive,ar] at found
    | some p =>
      cases br : primitive v b with
      | none => simp [primitive,ar,br] at found
      | some q =>
        have equality : TyTerm.union p q = t := by simpa [primitive,ar,br] using found
        subst t
        simp only [IR.read,FamilySemantics.unionComp,TyTerm.eval,ia _ ar,ib _ br]
        rfl
  | call c _ =>
    obtain rfl := Option.some.inj found
    exact (BaseUnionOrder.eval_term (v c.result).items).symm
  | _ => contradiction

structure Test (v : Fin n → Mask) (ir : IR n) where
  answer : Bool
  exact : answer = true ↔ ir.holds (valuation v)

def combine {v : Fin n → Mask} {a b : IR n} (p : Test v a) (q : Test v b) :
    {answer : Bool // answer = true ↔ a.holds (valuation v) ∧ b.holds (valuation v)} :=
  ⟨p.answer && q.answer,Bool.and_eq_true_iff.trans (and_congr p.exact q.exact)⟩

def test (v : Fin n → Mask) : (ir : IR n) → Option (Test v ir)
  | .ready _ => some ⟨true,by simp [IR.holds]⟩
  | .pair a b | .branch a b => do
    let pa ← test v a
    let pb ← test v b
    let both := combine pa pb
    some ⟨both.val,both.property⟩
  | .variant _ a => do
    let p ← test v a
    some ⟨p.answer,p.exact⟩
  | .call cap a =>
    if pureArg : immediatePure a = true then do
      let pa ← test v a
      match known : primitive v a with
      | none => none
      | some t =>
        let goal := (v cap.parameter).term
        match check : FiniteUnionReduction.compare t goal with
        | none => none
        | some b => some ⟨pa.answer && b,by
          have ce := FiniteUnionReduction.exact_comparison t goal b check Empty.elim
          have dom : goal.eval Common.model Empty.elim = (cap.interpret (valuation v)).accepts :=
            BaseUnionOrder.eval_term (v cap.parameter).items
          have valueEq := primitive_eval v a t known
          constructor
          · intro yes
            obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp yes
            refine ⟨pa.exact.mp h,⟨?_,(immediate_exact (valuation v) a).mpr pureArg⟩⟩
            change Common.Subtype (a.read (valuation v)).1 (cap.interpret (valuation v)).accepts
            rw [valueEq,← dom]
            exact ce.mpr k
          · rintro ⟨allowed,vsub,rsub⟩
            apply Bool.and_eq_true_iff.mpr
            refine ⟨pa.exact.mpr allowed,ce.mp ?_⟩
            rw [dom,← valueEq]
            exact vsub⟩
    else some ⟨false,by
      constructor
      · intro bad
        contradiction
      · rintro ⟨_,_,pureRow⟩
        exact False.elim (pureArg ((immediate_exact (valuation v) a).mp pureRow))⟩

variable {table : List (SymbolicCenter.Ref n)} {t : Yulang.I141.C675.Resolved 1}
theorem validated_models (p : ResidualComposition.Packet table t) (v : Fin n → Mask)
    (result : Test v p.ir) :
    result.answer = true ↔ ∃ out, FamilySemantics.Typed table t (valuation v) out :=
  result.exact.trans (ResidualComposition.source_models p (valuation v)).symm

end Yulang.I144.C690.ResidualGate
