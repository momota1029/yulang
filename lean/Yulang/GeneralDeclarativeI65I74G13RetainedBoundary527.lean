import Yulang.GeneralDeclarativeI65I74G13ActualPostfit527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEntailment320 (model_append)
open CommonNominalFullCarrier (Equivalent)
open RetainedFull445 (FullProblem)

theorem existing_same_state_exact_ties_do_not_strengthen_its_old_fitting_models527
    (p : FullProblem) (rows : List CenterReceipt527)
    (already : ∀ r ∈ rows, r.equation ∈ p.old.state.core.current.ordinary.equations)
    (m : Model) :
    FitsWithCenterTape527 p rows m ↔ FitsFull p.state m := by
  constructor
  · exact And.left
  · intro old
    unfold FitsWithCenterTape527
    refine ⟨old,(model_append _).mpr ⟨old.1.1.1,?_⟩⟩
    intro eq h
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp h
    exact old.1.1.1.2 _ (already r hit)

theorem exact_full_postfit_explains_every_existing_same_named_pair_not_only_the_first_edge527
    (p : FullProblem) {d : Declaration} (row : RepeatedRow403 p.old.root d)
    {rs : List CenterReceipt527} (source : ExactCenterTape527 Capture.center row.binders
      p.old.root.demand.arguments rs) (m : Model) (fit : FitsWithCenterTape527 p rs m)
    {i j n : Nat} {a b : Capture}
    (ni : row.binders[i]? = some n) (nj : row.binders[j]? = some n)
    (atI : p.old.root.demand.arguments[i]? = some a)
    (atJ : p.old.root.demand.arguments[j]? = some b) :
    Equivalent (m.assignment a.center).1 (m.assignment b.center).1 := by
  have named := (all_exact_post_choice_center_rows_preserve_old_full_constraints_and_enforce_only_the_real_groups527
    p row source m).mp fit |>.2
  have firsts := (agreement_on_the_actual_first_source_is_exactly_old_selected_input_agreement527 ..).mpr named
  exact every_two_original_occurrences_with_the_same_binder_have_equivalent_actual_centers527
    row.sameArity (fun _ _ x => ⟨x.2,x.1⟩)
    (fun _ _ _ x y => ⟨CommonNominalFullCarrier.subtype_trans x.1 y.1,
      CommonNominalFullCarrier.subtype_trans y.2 x.2⟩) firsts ni nj atI atJ

theorem if_old_models_force_two_actual_same_named_centers_to_disagree_no_added_tape_can_make_them_fit527
    (p : FullProblem) {d : Declaration} (row : RepeatedRow403 p.old.root d)
    {rs : List CenterReceipt527}
    (source : ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments rs)
    {i j n : Nat} {a b : Capture}
    (ni : row.binders[i]? = some n) (nj : row.binders[j]? = some n)
    (ai : p.old.root.demand.arguments[i]? = some a) (bj : p.old.root.demand.arguments[j]? = some b)
    (oldConflict : ∀ m, FitsFull p.state m → ¬ Equivalent (m.assignment a.center).1 (m.assignment b.center).1) :
    ¬ ∃ m, FitsWithCenterTape527 p rs m := by
  rintro ⟨m,fit⟩
  exact oldConflict m fit.1
    (exact_full_postfit_explains_every_existing_same_named_pair_not_only_the_first_edge527
      p row source m fit ni nj ai bj)

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
