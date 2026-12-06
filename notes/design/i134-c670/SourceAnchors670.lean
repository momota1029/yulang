import AuthoredBody670
import MaximalFlow668

namespace Dots.I134.C670
open Dots.I137.C669 Dots.I137.C667.Mask Dots.I134.C668 Dots.I134.C667
open Yulang.Effects Yulang.RowFlowSchemes Dots.I134.C666

abbrev ExactOperation := OperationKey Bytes Bytes Unit
abbrev DisplayedFamily := EffectKey Bytes Unit

def oneSourceAnchor (raw : Bytes) (known : List ExactOperation) :
    Option Range → Option (Option (Row ExactOperation))
  | none => some none
  | some w => do
    let b ← fromOriginal raw w
    if (bodyRow b).all (fun r => known.contains r.key) then
      some (some (bodyRow b))
    else none

def OneAnchorWritten (raw : Bytes) (known : List ExactOperation) :
    Option Range → Option (Row ExactOperation) → Prop
  | none,saved => saved = none
  | some w,saved => ∃ b, BodyOriginWritten raw w b ∧ (∀ r ∈ bodyRow b, r.key ∈ known) ∧
      saved = some (bodyRow b)

theorem one_authored_anchor_exact (raw : Bytes) (known : List ExactOperation)
    (span : Option Range) (saved : Option (Row ExactOperation)) :
    oneSourceAnchor raw known span = some saved ↔ OneAnchorWritten raw known span saved := by
  cases span with
  | none => simp [oneSourceAnchor,OneAnchorWritten,eq_comm]
  | some w =>
    simp only [oneSourceAnchor,OneAnchorWritten,Option.bind_eq_bind,Option.bind_eq_some_iff,body_origin_exact,
      List.all_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨b,body,h⟩
      by_cases good : ∀ r ∈ bodyRow b, r.key ∈ known
      · exact ⟨b,body,good,(Option.some.inj (by simpa only [ite_eq_left good] using h)).symm⟩
      · simp [good] at h
    · rintro ⟨b,body,good,rfl⟩
      exact ⟨b,body,by simp only [ite_eq_left good]⟩

def boundedAnchors (raw : Bytes) (known : List ExactOperation)
    (spans : Fin n → Option Range) : Option (Fin n → Option (Row ExactOperation)) :=
  if enough : (List.finRange n).all (fun i => (oneSourceAnchor raw known (spans i)).isSome) = true then
    some (fun i => (oneSourceAnchor raw known (spans i)).get
      (List.all_eq_true.mp enough i (List.mem_finRange i)))
  else none

theorem every_source_anchor_is_read_without_default (raw : Bytes) (known : List ExactOperation)
    (spans : Fin n → Option Range) (fixed : Fin n → Option (Row ExactOperation)) :
    boundedAnchors raw known spans = some fixed ↔
      ∀ i, OneAnchorWritten raw known (spans i) (fixed i) := by
  constructor
  · intro h
    unfold boundedAnchors at h
    split at h
    · rename_i sufficient
      have e := Option.some.inj h
      intro i
      apply (one_authored_anchor_exact _ _ _ _).mp
      have made := Option.some_get (List.all_eq_true.mp sufficient i (List.mem_finRange i))
      exact (congrArg (fun f => some (f i)) e).symm.trans made |>.symm
    · contradiction
  · intro h
    have e (i : Fin n) := (one_authored_anchor_exact _ _ _ _).mpr (h i)
    have pass : (List.finRange n).all (fun i => (oneSourceAnchor raw known (spans i)).isSome) = true := by
      exact List.all_eq_true.mpr (fun i _ => by simp [e i])
    unfold boundedAnchors
    split
    · rename_i checked
      apply congrArg some
      funext i
      have r := Option.some_get (List.all_eq_true.mp checked i (List.mem_finRange i))
      exact Option.some.inj (r.trans (e i))
    · contradiction

def authoredRowCheck (problem : Problem n) (palette : Row ExactOperation)
    (display : Fin n → Row DisplayedFamily) (raw : Bytes)
    (known : List ExactOperation) (spans : Fin n → Option Range) : Bool :=
  (boundedAnchors raw known spans).any (fun fixed => validateCeiling problem palette fixed display)

theorem supported_row_check_with_original_body_anchors_exact
    (problem : Problem n) (palette : Row ExactOperation) (display : Fin n → Row DisplayedFamily)
    (raw : Bytes) (known : List ExactOperation) (spans : Fin n → Option Range)
    (supportedSyntax : supported problem = true) :
    authoredRowCheck problem palette display raw known spans = true ↔
      ∃ fixed v, (∀ i, OneAnchorWritten raw known (spans i) (fixed i)) ∧
        BoundedRows palette v ∧ Models (rowAlgebra ExactOperation) problem v ∧
        Extends fixed v ∧ Projects familyOccurrence display v := by
  unfold authoredRowCheck
  cases h : boundedAnchors raw known spans with
  | none =>
    constructor
    · simp [Option.any]
    · rintro ⟨fixed,_,orig,_⟩
      have eq := (every_source_anchor_is_read_without_default _ _ _ _).mpr orig
      simp [h] at eq
  | some fixed =>
    constructor
    · intro result
      have check : validateCeiling problem palette fixed display = true := result
      obtain ⟨v,bounds,model,prescribed,family⟩ :=
        (greatest_solver_validation_iff _ _ _ _ supportedSyntax).mp check
      exact ⟨fixed,v,(every_source_anchor_is_read_without_default _ _ _ _).mp h,
        bounds,model,prescribed,family⟩
    · rintro ⟨other,v,orig,bounds,model,prescribed,family⟩
      have e := (every_source_anchor_is_read_without_default _ _ _ _).mpr orig
      have same := Option.some.inj (e.symm.trans h)
      subst other
      exact (greatest_solver_validation_iff _ _ _ _ supportedSyntax).mpr
        ⟨v,bounds,model,prescribed,family⟩

#print axioms one_authored_anchor_exact
#print axioms every_source_anchor_is_read_without_default
#print axioms supported_row_check_with_original_body_anchors_exact
end Dots.I134.C670
