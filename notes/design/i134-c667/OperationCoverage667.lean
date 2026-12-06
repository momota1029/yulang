import OperationProjection667

namespace Dots.I134.C667
open Yulang.Effects

variable {Fam Op Arg : Type}
variable [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg]

abbrev Ops (Fam Op Arg : Type) := OperationKey Fam Op Arg

def shown (h : List (Ops Fam Op Arg)) : List (EffectKey Fam Arg) :=
  h.map OperationKey.toEffectKey

def spurious (h : List (Ops Fam Op Arg)) (o : Occurrence (Ops Fam Op Arg)) : Prop :=
  Capturable (shown h) (familyOccurrence o) ∧ ¬ Capturable h o

instance (h : List (Ops Fam Op Arg)) (o : Occurrence (Ops Fam Op Arg)) :
    Decidable (spurious h o) := by unfold spurious; infer_instance

omit [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg] in
theorem exact_capture_implies_shown (h : List (Ops Fam Op Arg)) (o : Occurrence (Ops Fam Op Arg))
    (a : Capturable h o) : Capturable (shown h) (familyOccurrence o) :=
  ⟨List.mem_map.mpr ⟨o.key,a.1,rfl⟩,a.2⟩

/-- The difference in selected occurrence counts is exactly the number
of visible coarse-only occurrences, with multiplicity. This does not
alter the core's extensional row inclusion; it is a list audit fact. -/
theorem count_capture_discrepancy (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg)) :
    (captured (shown h) (familyRow row)).length =
      (captured h row).length + (row.filter (fun o => decide (spurious h o))).length := by
  induction row with
  | nil => rfl
  | cons o row ih =>
    have can : Capturable h o → Capturable (shown h) (familyOccurrence o) := exact_capture_implies_shown _ _
    by_cases a : Capturable h o
    · have b := can a
      have c : ¬ spurious h o := by simp [spurious,a]
      simp only [captured,familyRow,List.map_cons,List.filter_cons,
        decide_eq_true a,decide_eq_true b,decide_eq_false c,ite_true,Bool.false_eq_true,ite_false,List.length_cons] at ih ⊢
      omega
    · by_cases b : Capturable (shown h) (familyOccurrence o)
      · have c : spurious h o := ⟨b,a⟩
        simp only [captured,familyRow,List.map_cons,List.filter_cons,
          decide_eq_false a,decide_eq_true b,decide_eq_true c,ite_true,Bool.false_eq_true,ite_false,List.length_cons] at ih ⊢
        omega
      · have c : ¬ spurious h o := fun e => b e.1
        simp only [captured,familyRow,List.map_cons,List.filter_cons,
          decide_eq_false a,decide_eq_false b,decide_eq_false c,Bool.false_eq_true,ite_false] at ih ⊢
        exact ih

def coverOn (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg)) : Prop :=
  ∀ o ∈ row, Capturable (shown h) (familyOccurrence o) → Capturable h o

theorem count_exact_iff_local_coverage (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg)) :
    (captured (shown h) (familyRow row)).length = (captured h row).length ↔ coverOn h row := by
  constructor
  · intro eq x mem coarse
    by_cases selected : Capturable h x
    · exact selected
    · have bad : spurious h x := ⟨coarse,selected⟩
      have member : x ∈ row.filter (fun o => decide (spurious h o)) :=
        List.mem_filter.mpr ⟨mem,decide_eq_true bad⟩
      have positive := List.length_pos_of_mem member
      have count := count_capture_discrepancy h row
      omega
  · intro hcover
    have no : ∀ x ∈ row, ¬ spurious h x := fun x hx bad => bad.2 (hcover x hx bad.1)
    have empty : row.filter (fun o => decide (spurious h o)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x m
      obtain ⟨belongs,b⟩ := List.mem_filter.mp m
      exact no x belongs (of_decide_eq_true b)
    simp [count_capture_discrepancy h row,empty]

theorem covered_local_selection_commutes (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg))
    (cover : coverOn h row) :
    captured (shown h) (familyRow row) = familyRow (captured h row) := by
  induction row with
  | nil => rfl
  | cons o r ih =>
    have head : Capturable (shown h) (familyOccurrence o) ↔ Capturable h o :=
      ⟨cover o (by simp),exact_capture_implies_shown _ _⟩
    have tail : coverOn h r := fun x mem => cover x (by simp [mem])
    have d := ih tail
    by_cases h' : Capturable h o
    · have b := head.mpr h'
      simp [captured,familyRow,b,h'] at d ⊢
      exact d
    · have b : ¬ Capturable (shown h) (familyOccurrence o) := fun good => h' (head.mp good)
      simp [captured,familyRow,b,h'] at d ⊢
      exact d

theorem coarse_residual_underapproximates (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg)) :
    RowSubset (residual (shown h) (familyRow row)) (familyRow (residual h row)) := by
  intro o ho
  have filt := List.mem_filter.mp ho
  obtain ⟨original,source,rfl⟩ := List.mem_map.mp filt.1
  apply List.mem_map.mpr
  refine ⟨original,List.mem_filter.mpr ⟨source,?_⟩,rfl⟩
  have no : ¬ Capturable (shown h) (familyOccurrence original) := by simpa using filt.2
  have exactNo : ¬ Capturable h original := fun x => no (exact_capture_implies_shown _ _ x)
  simp [exactNo]

theorem covered_local_residual_commutes (h : List (Ops Fam Op Arg)) (row : Row (Ops Fam Op Arg))
    (cover : coverOn h row) :
    residual (shown h) (familyRow row) = familyRow (residual h row) := by
  induction row with
  | nil => rfl
  | cons o r ih =>
    have head : Capturable (shown h) (familyOccurrence o) ↔ Capturable h o :=
      ⟨cover o (by simp),exact_capture_implies_shown _ _⟩
    have tail : coverOn h r := fun x mem => cover x (by simp [mem])
    have d := ih tail
    by_cases h' : Capturable h o
    · have b := head.mpr h'
      simp [residual,familyRow,b,h'] at d ⊢
      exact d
    · have b : ¬ Capturable (shown h) (familyOccurrence o) := fun x => h' (head.mp x)
      simp [residual,familyRow,b,h'] at d ⊢
      exact d

omit [DecidableEq Fam] [DecidableEq Op] [DecidableEq Arg] in
theorem blocked_occurrence_is_never_coarse_only (h : List (Ops Fam Op Arg))
    (o : Occurrence (Ops Fam Op Arg)) (held : o.barriers ≠ []) :
    ¬ spurious h o := fun bad => held bad.1.2

#print axioms exact_capture_implies_shown
#print axioms count_capture_discrepancy
#print axioms count_exact_iff_local_coverage
#print axioms covered_local_selection_commutes
#print axioms coarse_residual_underapproximates
#print axioms covered_local_residual_commutes
#print axioms blocked_occurrence_is_never_coarse_only

end Dots.I134.C667
