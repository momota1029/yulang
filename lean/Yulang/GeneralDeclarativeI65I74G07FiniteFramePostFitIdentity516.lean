import Yulang.GeneralDeclarativeI65I74G07FiniteOriginalReportAnchor516

set_option maxHeartbeats 21000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 NamedMixedOutput401 NamedMixedTree401 B6MixedRhs401
  substituteMixedRhs401 instantiateName401 evaluateMixedRhs401 actualNamedMixedRead401 NamedMixedReceipt401)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (DeclarationChecked)
open RetainedFull445 (FullProblem)

theorem retie_to_identical_slots_preserves_the_actual_typed_output_for_every_model516
    {s active pat} {old new : Nat → Option Capture}
    (same : old = new) (plan : B6MixedRhs401 s active pat)
    (written : NamedMixedTree401 s old active pat)
    (eq : substituteMixedRhs401 (instantiateName401 old) plan = some written) (m : I72.Model) :
    evaluateMixedRhs401 (actualNamedMixedRead401 m)
      (retieNamedRhsToIdenticalSlots516 same plan written eq).val =
    evaluateMixedRhs401 (actualNamedMixedRead401 m) written := by
  cases same; rfl

theorem normalized_frame_has_the_identical_original_target_equation_for_every_model516
    {s q atlas} (f : AuthoredBodyFrame393 s q) (h : DeclarationChecked c roles f.decl)
    (i : Fin q.demand.outputs.length) (o : NamedMixedOutput401 atlas f i) (m : I72.Model) :
    (retieExactOutputToFiniteFrame516 f h i o).receipt.actualEquation m = o.receipt.actualEquation m := by
  have same := retie_to_identical_slots_preserves_the_actual_typed_output_for_every_model516
    (restored_original_frame_keeps_every_lexical_slot_for_every_output_body516 f h o.body).symm
    o.plan o.rhs o.formed m
  unfold NamedMixedReceipt401.actualEquation
  exact congrArg (Option.map (fun ty => (q.demand.outputs[i].target,ty))) same

def EveryOriginalRowMeans516 {s : I72.State} (rows : List (RetainedEquation s)) (m : I72.Model) : Prop :=
  ∀ row ∈ rows, row.Means m

theorem original_rows_append_have_the_same_two_meaning_obligations516
    {s : I72.State} (x y : List (RetainedEquation s)) (m : I72.Model) :
    EveryOriginalRowMeans516 (x++y) m ↔ EveryOriginalRowMeans516 x m ∧ EveryOriginalRowMeans516 y m := by
  constructor
  · intro h
    exact ⟨fun e hit => h e (List.mem_append_left _ hit), fun e hit => h e (List.mem_append_right _ hit)⟩
  · rintro ⟨l,r⟩ row hit
    exact (List.mem_append.mp hit).elim (l row) (r row)

private theorem every_written_row_meaning_is_checked_at_its_original_output_ordinal516
    {s : I72.State} {n : Nat} (r : Fin n → RetainedEquation s) (m : I72.Model) :
    EveryOriginalRowMeans516 (List.ofFn r) m ↔ ∀ i, (r i).Means m := by
  constructor
  · intro h i
    exact h (r i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro h e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact h i

theorem the_same_actual_outputs_have_exactly_the_same_model_constraint516
    {p : FullProblem} {q : I72.Request} (e : Event p.old.state q) (h : GeneralNode e) (m : I72.Model) :
    EveryOriginalRowMeans516 (originalEventRows509 (p := p) (restoreOriginalEventWithFiniteFrame516 e h)) m ↔
    EveryOriginalRowMeans516 (originalEventRows509 (p := p) e) m := by
  unfold originalEventRows509
  simp only [every_written_row_meaning_is_checked_at_its_original_output_ordinal516]
  apply forall_congr'
  intro i
  unfold RetainedEquation.Means
  dsimp only [RetainedEquation.target]
  change (∃ t, (retieExactOutputToFiniteFrame516 e.frame h.checked i (e.outputs i)).receipt.actualEquation m =
                some (q.demand.outputs[i].target,t) ∧
        CommonNominalFullCarrier.Equivalent (m.assignment q.demand.outputs[i].target).1 t) ↔
    (∃ t, (e.outputs i).receipt.actualEquation m = some (q.demand.outputs[i].target,t) ∧
        CommonNominalFullCarrier.Equivalent (m.assignment q.demand.outputs[i].target).1 t)
  rw [normalized_frame_has_the_identical_original_target_equation_for_every_model516]

private theorem transport_across_equal_ordered_children_keeps_original_forest_rows516
    {p ds} {qs other : List I72.Request} (same : qs = other)
    (f : OriginalSelectedForest508 p qs ds) :
    originalForestRows509 (reindexOriginalForestByEqualChildren516 same f) = originalForestRows509 f := by
  cases same
  rfl

mutual
theorem the_restored_tree_has_exactly_the_same_model_obligations_for_its_written_rows516
    {p q d} (t : OriginalSelectedTree508 p q d) (m : I72.Model) :
    EveryOriginalRowMeans516 (originalTreeRows509 (restoreFiniteSelectedTree516 t)) m ↔
      EveryOriginalRowMeans516 (originalTreeRows509 t) m := by
  cases t with
  | node e chosen kids =>
    simp only [restoreFiniteSelectedTree516,originalTreeRows509,
      original_rows_append_have_the_same_two_meaning_obligations516,
      transport_across_equal_ordered_children_keeps_original_forest_rows516,
      the_same_actual_outputs_have_exactly_the_same_model_constraint516 e chosen.node m,
      the_restored_forest_has_exactly_the_same_model_obligations_for_its_written_rows516 kids m]

theorem the_restored_forest_has_exactly_the_same_model_obligations_for_its_written_rows516
    {p qs ds} (f : OriginalSelectedForest508 p qs ds) (m : I72.Model) :
    EveryOriginalRowMeans516 (originalForestRows509 (restoreFiniteSelectedForest516 f)) m ↔
      EveryOriginalRowMeans516 (originalForestRows509 f) m := by
  cases f with
  | nil => rfl
  | cons h r =>
    simp only [restoreFiniteSelectedForest516,originalForestRows509,
      original_rows_append_have_the_same_two_meaning_obligations516,
      the_restored_tree_has_exactly_the_same_model_obligations_for_its_written_rows516 h m,
      the_restored_forest_has_exactly_the_same_model_obligations_for_its_written_rows516 r m]
end

theorem finite_anchoring_alters_neither_the_original_literal_report_nor_the_postfit_models516
    {p s k lo hi uKey r} (anchor : OriginalSelectedWriteAnchor515 (p := p) s k lo hi uKey r)
    (m : I72.Model) :
    (restoreFiniteOriginalReportAnchor516 anchor).rows.map decodeRowWrite509 = anchor.rows.map decodeRowWrite509 ∧
      (FitsFull (restoreFiniteOriginalReportAnchor516 anchor).post.state m ↔ FitsFull anchor.post.state m) := by
  refine ⟨(anchor_uses_the_actual_literal_rows_in_the_original_order515
    (restoreFiniteOriginalReportAnchor516 anchor)).1.trans
      (anchor_uses_the_actual_literal_rows_in_the_original_order515 anchor).1.symm,?_⟩
  change FitsFull (appendExactRows509 p (originalTreeRows509 (restoreFiniteSelectedTree516 anchor.tree))).state m ↔
    FitsFull (appendExactRows509 p (originalTreeRows509 anchor.tree)).state m
  rw [appending_original_target_rows_keeps_all_old_constraints509,appending_original_target_rows_keeps_all_old_constraints509]
  exact and_congr_right' (the_restored_tree_has_exactly_the_same_model_obligations_for_its_written_rows516 anchor.tree m)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
