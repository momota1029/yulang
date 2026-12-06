import MaximalLift668

namespace Dots.I134.C668
open Dots.I134.C666 Yulang.Effects Yulang.RowFlowSchemes Dots.I134.C667

variable {n : Nat} {K A B : Type}

def checkFlat [DecidableEq K] (flat : FlatProblem n) (v : Fin n → Row K) : Bool :=
  flat.all fun c =>
    match c with
    | .flow i j => (v i).all (fun a => decide (a ∈ v j))
    | .pure i => (v i).isEmpty

theorem flat_check_exact [DecidableEq K] (flat : FlatProblem n) (v : Fin n → Row K) :
    checkFlat flat v = true ↔ FlatModels (rowAlgebra K) flat v := by
  simp only [checkFlat,List.all_eq_true,FlatModels]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  cases c with
  | flow i j => simp [FlatConstraint.Holds,rowAlgebra,RowSubset,List.all_eq_true]
  | pure i =>
    constructor
    · intro h
      change RowSubset (v i) []
      have isNil : v i = [] := List.isEmpty_iff.mp h
      rw [isNil]
      exact fun _ e => e
    · intro h
      have h' : RowSubset (v i) [] := h
      apply List.isEmpty_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a m
      simpa using h' a m

def equivalentCheck [DecidableEq A] (r s : List A) : Bool :=
  r.all (fun x => decide (x ∈ s)) && s.all (fun x => decide (x ∈ r))

theorem equivalent_check_exact [DecidableEq A] (r s : List A) :
    equivalentCheck r s = true ↔ SameRow r s := by
  simp [equivalentCheck,SameRow,Incl,List.all_eq_true]

def checkPrescribed [DecidableEq A] (fixed : Fin n → Option (List A)) (r : Fin n → List A) : Bool :=
  (List.finRange n).all fun i =>
    match fixed i with
    | none => true
    | some row => equivalentCheck (r i) row

theorem check_prescribed_exact [DecidableEq A] (fixed : Fin n → Option (List A))
    (r : Fin n → List A) :
    checkPrescribed fixed r = true ↔ Extends fixed r := by
  simp only [checkPrescribed,List.all_eq_true,List.mem_finRange,true_implies,Extends]
  apply forall_congr'
  intro i
  cases e : fixed i with
  | none => simp
  | some row => simp [equivalent_check_exact]

def checkImage [DecidableEq B] (f : A → B) (display : Fin n → List B) (r : Fin n → List A) : Bool :=
  (List.finRange n).all fun i => equivalentCheck ((r i).map f) (display i)

theorem check_image_exact [DecidableEq B] (f : A → B) (display : Fin n → List B) (r : Fin n → List A) :
    checkImage f display r = true ↔ Projects f display r := by
  simp [checkImage,List.all_eq_true,equivalent_check_exact,Projects]

def reachDec (flat : FlatProblem n) (i j : Fin n) : Decidable (Reaches flat i j) :=
  decidable_of_iff (j ∈ reachable flat i) (reachable_exact flat i j)

def finiteCeiling {Fam Op Arg : Type} [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (flat : FlatProblem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) : Fin n → Row (OperationKey Fam Op Arg) :=
  @ceilingRow (Fin n) (Occurrence (OperationKey Fam Op Arg)) (Occurrence (EffectKey Fam Arg))
    inferInstance inferInstance palette familyOccurrence (List.finRange n) (Reaches flat)
    (reachDec flat) fixed display

def validateCeiling {Fam Op Arg : Type} [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (problem : Problem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) : Bool :=
  let flat := flatten problem
  let r := finiteCeiling flat palette fixed display
  supported problem && checkFlat flat r && checkPrescribed fixed r &&
    checkImage familyOccurrence display r

theorem validate_ceiling_sound {Fam Op Arg : Type} [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (problem : Problem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg))
    (pass : validateCeiling problem palette fixed display = true) :
    let r := finiteCeiling (flatten problem) palette fixed display
    BoundedRows palette r ∧ Models (rowAlgebra (OperationKey Fam Op Arg)) problem r ∧
      Extends fixed r ∧ Projects familyOccurrence display r := by
  simp only [validateCeiling,Bool.and_eq_true,flat_check_exact,
    check_prescribed_exact,check_image_exact] at pass
  obtain ⟨⟨⟨supp,model⟩,prescribed⟩,image⟩ := pass
  refine ⟨?_,(flatten_models_iff _ _ supp _).mp model,prescribed,image⟩
  intro i a h
  unfold finiteCeiling at h
  exact (List.mem_filter.mp h).1

theorem validate_ceiling_complete {Fam Op Arg : Type} [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (problem : Problem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg))
    (supp : supported problem = true)
    (found : ∃ v, BoundedRows palette v ∧ Models (rowAlgebra (OperationKey Fam Op Arg)) problem v ∧
      Extends fixed v ∧ Projects familyOccurrence display v) :
    validateCeiling problem palette fixed display = true := by
  let flat := flatten problem
  let f := (@familyOccurrence Fam Op Arg)
  letI : DecidableRel (Reaches flat) := reachDec flat
  obtain ⟨v,within,model,anchor,proj⟩ := found
  have fm := (flatten_models_iff _ _ supp _).mpr model
  obtain ⟨flow,pure⟩ := (flat_exact_flow_and_pure flat v).mp fm
  have complete : (∀ i : Fin n, i ∈ List.finRange n) := by intro i; simp
  have r := ceiling_is_greatest_solution palette f (List.finRange n) complete
    (Reaches flat) (fun i => .nil i) (fun _ _ _ h j => h.append j) fixed display
    ⟨v,within,flow,anchor,proj⟩
  have diag : PureRows flat (finiteCeiling flat palette fixed display) := by
    intro i member
    have v0 := pure i member
    have p := (proj i).2
    rw [v0] at p
    have empty : display i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ma
      simpa using p a ma
    have z := (r.2.2.2.1 i).1
    change Incl ((finiteCeiling flat palette fixed display i).map f) (display i) at z
    rw [empty] at z
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ma
    have hm : f a ∈ (finiteCeiling flat palette fixed display i).map f :=
      List.mem_map.mpr ⟨a,ma,rfl⟩
    simpa using z _ hm
  have rflow : Flow (Reaches flat) (finiteCeiling flat palette fixed display) := r.2.1
  have rm := (flat_exact_flow_and_pure flat _).mpr ⟨rflow,diag⟩
  have goodAnchor : Extends fixed (finiteCeiling flat palette fixed display) := r.2.2.1
  have goodImage : Projects f display (finiteCeiling flat palette fixed display) := r.2.2.2.1
  simp only [validateCeiling,Bool.and_eq_true,flat_check_exact,check_prescribed_exact,check_image_exact]
  exact ⟨⟨⟨supp,rm⟩,goodAnchor⟩,goodImage⟩

theorem greatest_solver_validation_iff {Fam Op Arg : Type}
    [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (problem : Problem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (supp : supported problem = true) :
    validateCeiling problem palette fixed display = true ↔
    ∃ v, BoundedRows palette v ∧ Models (rowAlgebra (OperationKey Fam Op Arg)) problem v ∧
      Extends fixed v ∧ Projects familyOccurrence display v :=
  ⟨fun pass => ⟨finiteCeiling (flatten problem) palette fixed display,
    validate_ceiling_sound problem palette fixed display pass⟩,
    validate_ceiling_complete problem palette fixed display supp⟩

#print axioms flat_check_exact
#print axioms equivalent_check_exact
#print axioms check_prescribed_exact
#print axioms check_image_exact
#print axioms validate_ceiling_sound
#print axioms validate_ceiling_complete
#print axioms greatest_solver_validation_iff


theorem every_other_flat_solution_below_executable {Fam Op Arg : Type}
    [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]
    (problem : Problem n) (palette : Row (OperationKey Fam Op Arg))
    (fixed : Fin n → Option (Row (OperationKey Fam Op Arg)))
    (display : Fin n → Row (EffectKey Fam Arg)) (supp : supported problem = true)
    (other : Fin n → Row (OperationKey Fam Op Arg))
    (bounded : BoundedRows palette other)
    (model : Models (rowAlgebra (OperationKey Fam Op Arg)) problem other)
    (anchors : Extends fixed other) (projection : Projects familyOccurrence display other) :
    ∀ i, RowSubset (other i) (finiteCeiling (flatten problem) palette fixed display i) := by
  let flat := flatten problem
  letI : DecidableRel (Reaches flat) := reachDec flat
  have valid := (flatten_models_iff _ _ supp _).mpr model
  have flow := (flat_exact_flow_and_pure flat _).mp valid
  exact lift_below_ceiling palette familyOccurrence (List.finRange n) (by simp) (Reaches flat)
    fixed display other bounded flow.1 anchors projection

#print axioms every_other_flat_solution_below_executable

end Dots.I134.C668
