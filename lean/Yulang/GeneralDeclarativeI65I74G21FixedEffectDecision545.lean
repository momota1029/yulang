import Yulang.GeneralDeclarativeI65I74G21FixedEffectRows545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence Row rowLe)

def feasible (ps : List Bits) (c : Constraints) (q : Term × Term) : Bool :=
  ps.all (fun y => (enumerateUnionFlags541 (roster c q)).any (fun x => passes c x y))

def uniform (ps : List Bits) (c : Constraints) (q : Term × Term) : Bool :=
  ps.all (fun y => (enumerateUnionFlags541 (roster c q)).all (fun x => !passes c x y || claim x y q))

inductive Answer where
  | noModel | implied | refuted
  deriving DecidableEq, Repr

def decideRows (ps : List Bits) (c : Constraints) (q : Term × Term) : Answer :=
  if feasible ps c q then
    if uniform ps c q then .implied else .refuted
  else .noModel

noncomputable def actualFlags (r : Rows) (o : Occurrence) : Bits := by
  classical
  exact fun n => decide (r n o)

theorem actual_flags_match (r : Rows) (o : Occurrence) : Matches r o (actualFlags r o) := by
  classical
  intro n
  unfold actualFlags
  exact Iff.of_eq (@decide_eq_true_eq (r n o) (Classical.propDecidable _))

abbrev PointChoice (f : Rows) (c : Constraints) (o : Occurrence) :=
  {p : Bits × Bits // Matches f o p.2 ∧ passes c p.1 p.2 = true}

theorem point_choices_from_profiles {f : Rows} {ps : List Bits} {c : Constraints} {q : Term × Term}
    (cert : ExactProfiles f ps) (ok : feasible ps c q = true) (o : Occurrence) :
    Nonempty (PointChoice f c o) := by
  obtain ⟨y,hy,my⟩ := cert.covers o
  obtain ⟨x,_,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok y hy)
  exact ⟨⟨(x,y),my,yes⟩⟩

def rowsOfChoices {f : Rows} {c : Constraints} (choice : ∀ o, PointChoice f c o) : Rows :=
  fun n o => (choice o).val.1 n = true

theorem choices_build_a_fitting_row_assignment {f : Rows} {c : Constraints}
    (choice : ∀ o, PointChoice f c o) : fits c (rowsOfChoices choice) f := by
  intro e he o
  have m : Matches (rowsOfChoices choice) o (choice o).val.1 := fun _ => Iff.rfl
  exact (local_passes_iff m (choice o).property.1).mp (choice o).property.2 e he

theorem feasible_iff_exists_actual_rows {f : Rows} {ps : List Bits} {c : Constraints} {q : Term × Term}
    (cert : ExactProfiles f ps) : feasible ps c q = true ↔ ∃ r, fits c r f := by
  constructor
  · intro ok
    let selected (o : Occurrence) := Classical.choice (point_choices_from_profiles cert ok o)
    exact ⟨rowsOfChoices selected,choices_build_a_fitting_row_assignment selected⟩
  · rintro ⟨r,fr⟩
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨o,hm⟩ := cert.realized y hy
    have localOK := (local_passes_iff (x := actualFlags r o) (y := y) (c := c) (actual_flags_match r o) hm).mpr
      (fun e he => fr e he o)
    obtain ⟨x,hx,ok,_⟩ := checked_copy c q (actualFlags r o) y
    exact List.any_eq_true.mpr ⟨x,hx,ok.trans localOK⟩

theorem verified_uniform_answer_holds_in_every_actual_fit {f : Rows} {ps : List Bits}
    {c : Constraints} {q : Term × Term} (cert : ExactProfiles f ps) (yes : uniform ps c q = true) :
    ∀ r, fits c r f → rowLe (q.1.rows r f) (q.2.rows r f) := by
  intro r hs o left
  obtain ⟨y,hy,my⟩ := cert.covers o
  let x := actualFlags r o
  have localOK := (local_passes_iff (x := x) (c := c) (actual_flags_match r o) my).mpr
    (fun e he => hs e he o)
  obtain ⟨z,hz,baseEq,goalEq⟩ := checked_copy c q x y
  have checked := List.all_eq_true.mp (List.all_eq_true.mp yes y hy) z hz
  rw [baseEq,goalEq,localOK] at checked
  have p : claim x y q = true := checked
  exact (term_point_semantics (actual_flags_match r o) my q.2).mp
    ((claim_iff x y q).mp p ((term_point_semantics (actual_flags_match r o) my q.1).mpr left))

theorem uniform_failure_has_a_real_countermodel_when_every_profile_can_fit
    {f : Rows} {ps : List Bits} {c : Constraints} {q : Term × Term}
    (cert : ExactProfiles f ps) (ok : feasible ps c q = true) (bad : uniform ps c q = false) :
    ∃ r, fits c r f ∧ ¬ rowLe (q.1.rows r f) (q.2.rows r f) := by
  classical
  obtain ⟨y,hy,ff⟩ := List.all_eq_false.mp bad
  have failY : (enumerateUnionFlags541 (roster c q)).all
      (fun x => !passes c x y || claim x y q) = false := Bool.eq_false_iff.mpr ff
  obtain ⟨x,_,ff⟩ := List.all_eq_false.mp failY
  have localOK : passes c x y = true := by
    cases e : passes c x y <;> simp_all
  have neg : claim x y q ≠ true := by
    simpa [localOK] using ff
  obtain ⟨point,real⟩ := cert.realized y hy
  let picked (o : Occurrence) : PointChoice f c o :=
    if here : o = point then ⟨(x,y),here.symm ▸ real,localOK⟩
    else Classical.choice (point_choices_from_profiles cert ok o)
  let r := rowsOfChoices picked
  have hit : Matches r point x := by
    intro n
    simp [r,rowsOfChoices,picked]
  refine ⟨r,choices_build_a_fitting_row_assignment picked,?_⟩
  intro h
  exact neg ((claim_iff x y q).mpr (fun a =>
    (term_point_semantics hit real q.2).mpr (h point ((term_point_semantics hit real q.1).mp a))))

theorem three_answers_keep_inconsistency_and_refutation_separate
    {f : Rows} {ps : List Bits} {c : Constraints} {q : Term × Term} (cert : ExactProfiles f ps) :
    (decideRows ps c q = .noModel ↔ ¬ ∃ r, fits c r f) ∧
    (decideRows ps c q = .implied ↔ (∃ r, fits c r f) ∧
      ∀ r, fits c r f → rowLe (q.1.rows r f) (q.2.rows r f)) ∧
    (decideRows ps c q = .refuted ↔ ∃ r, fits c r f ∧ ¬ rowLe (q.1.rows r f) (q.2.rows r f)) := by
  classical
  by_cases ok : feasible ps c q = true
  · have ex := (feasible_iff_exists_actual_rows cert).mp ok
    by_cases yes : uniform ps c q = true
    · have universal := verified_uniform_answer_holds_in_every_actual_fit cert yes
      have notbad : ¬ ∃ r, fits c r f ∧ ¬ rowLe (q.1.rows r f) (q.2.rows r f) := by
        rintro ⟨r,good,no⟩
        exact no (universal r good)
      simpa [decideRows,ok,yes,ex,notbad] using universal
    · have bad : uniform ps c q = false := Bool.eq_false_iff.mpr yes
      obtain ⟨r,good,no⟩ := uniform_failure_has_a_real_countermodel_when_every_profile_can_fit cert ok bad
      have notall : ¬ (∀ r, fits c r f → rowLe (q.1.rows r f) (q.2.rows r f)) := fun h => no (h r good)
      simp [decideRows,ok,yes,ex,notall,show ∃ r, fits c r f ∧ ¬ rowLe (q.1.rows r f) (q.2.rows r f) from ⟨r,good,no⟩]
  · have ex : ¬ ∃ r, fits c r f := fun h => ok ((feasible_iff_exists_actual_rows cert).mpr h)
    have no : ¬ ∃ r, fits c r f ∧ ¬ rowLe (q.1.rows r f) (q.2.rows r f) := fun ⟨r,h,_⟩ => ex ⟨r,h⟩
    simp [decideRows,ok,ex,no]

end Yulang.G21OriginalKind535.FixedEffect545
