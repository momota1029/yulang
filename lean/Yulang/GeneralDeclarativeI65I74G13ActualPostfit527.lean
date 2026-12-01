import Yulang.GeneralDeclarativeI65I74G13Goal527
import Yulang.GeneralDeclarativeI65I74G13EveryGroup527

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeEntailment320 (Holds model_append)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open RetainedFull445 (FullProblem)

def ModelCenterAgreement527 (m : Model) (x y : Nat) :=
  Equivalent (m.assignment x).1 (m.assignment y).1

theorem input_span_exists_at_the_same_original_binder_and_argument_position527
    (q : Request) {d : Declaration} (row : RepeatedRow403 q d) (n : Nat) (a : Capture) :
    (n,a) ∈ selectedInputSpans403 q row ↔
      ∃ j : Nat, row.binders[j]? = some n ∧ q.demand.arguments[j]? = some a := by
  unfold selectedInputSpans403
  rw [List.mem_iff_getElem?]
  exact ⟨fun ⟨j,h⟩ => ⟨j,List.getElem?_zip_eq_some.mp h⟩,
    fun ⟨j,h⟩ => ⟨j,List.getElem?_zip_eq_some.mpr h⟩⟩

theorem agreement_on_the_actual_first_source_is_exactly_old_selected_input_agreement527
    (q : Request) {d : Declaration} (row : RepeatedRow403 q d) (m : Model) :
    AllFirstCenterAgreements527 Capture.center row.binders q.demand.arguments
      (ModelCenterAgreement527 m) ↔ AgreementAtEverySameNamedSource527 q row m := by
  constructor
  · intro all n a seen
    obtain ⟨j,named,aj⟩ := (input_span_exists_at_the_same_original_binder_and_argument_position527 ..).mp seen
    obtain ⟨i,b,first,bi⟩ := original_first_exists_inside_the_actual_arguments527 row.binders
      q.demand.arguments row.sameArity n j named
    obtain ⟨names,earlier⟩ := (first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mp first
    have reads : selectedInput403 q row n = b := first_binding_at_original403 row.sameArity names bi earlier
    rw [reads]
    exact all n i j b a first named bi aj
  · intro all n i j a b first named ai bj
    obtain ⟨names,earlier⟩ := (first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mp first
    have reads : selectedInput403 q row n = a := first_binding_at_original403 row.sameArity names ai earlier
    have actual := all n b ((input_span_exists_at_the_same_original_binder_and_argument_position527 ..).mpr ⟨j,named,bj⟩)
    rw [reads] at actual
    exact actual

theorem all_exact_post_choice_center_rows_preserve_old_full_constraints_and_enforce_only_the_real_groups527
    (p : FullProblem) {d : Declaration} (row : RepeatedRow403 p.old.root d)
    {rs : List CenterReceipt527}
    (source : ExactCenterTape527 Capture.center row.binders p.old.root.demand.arguments rs)
    (m : Model) :
    FitsWithCenterTape527 p rs m ↔ FitsFull p.state m ∧ AgreementAtEverySameNamedSource527 p.old.root row m := by
  have eqs :=
    (exactly_the_receipts_force_every_source_center_to_its_own_first_equivalence_class527
      source (ModelCenterAgreement527 m) (fun _ => ⟨subtype_refl _,subtype_refl _⟩)).trans
      (agreement_on_the_actual_first_source_is_exactly_old_selected_input_agreement527 p.old.root row m)
  unfold FitsWithCenterTape527
  rw [model_append]
  constructor
  · rintro ⟨retained,_,ties⟩
    refine ⟨retained,eqs.mp ?_⟩
    intro r there
    exact ties r.equation (List.mem_map_of_mem there)
  · rintro ⟨retained,agree⟩
    refine ⟨retained,retained.1.1.1,?_⟩
    intro eq there
    obtain ⟨r,here,rfl⟩ := List.mem_map.mp there
    exact eqs.mpr agree r here

theorem fixed_G13_goal_for_the_original_elected_variable_head527 : G13Goal := by
  intro _ p ledger read gate chosen f winner row
  let rs := produceCenterTape527 Capture.center row.binders p.old.root.demand.arguments
  have source := produce_center_tape_has_every_original_repetition_in_source_order527
    Capture.center row.binders p.old.root.demand.arguments
  exact ⟨rs,checkOrderedCenterTape527 Capture.center row.binders p.old.root.demand.arguments,source,
    (fun ws => center_checker_rejects_each_missing_extra_reordered_or_forged_receipt527 _ _ _ ws),
    all_exact_post_choice_center_rows_preserve_old_full_constraints_and_enforce_only_the_real_groups527 p row source⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
