import Yulang.GeneralDeclarativeI65I74SurfaceA2I134FaultOrder654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

/-- Physical interpretations of the retained ordinary input and head may
depend on the file-qualified windows. The second written argument belongs
to RowKey, not the value domain. -/
def AnchoredValuePort (p : ScopedTypedWhere654) (w : GroundDict654)
    (v : Fin 4 → RegularVal635) (input : FileSite → Shape → RegularVal635)
    (demand : FileSite → Pat → RegularVal635) : Prop :=
  v (leftSlot .actualAnchor) =
    input w.actualPort (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver) ∧
  v (leftSlot .demandAnchor) = demand w.demandPort w.selected.head.head.first

def OriginalPortRelation (p : ScopedTypedWhere654) (w : GroundDict654)
    (v : Fin 4 → RegularVal635) (input : FileSite → Shape → RegularVal635)
    (demand : FileSite → Pat → RegularVal635) : Prop :=
  let eqv := RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True)
  eqv (v (leftSlot .actual)) (v (leftSlot .demand)) ∧
  eqv (v (leftSlot .actual))
    (input w.actualPort (shapeAtRead p.prelude.graph p.inputs.source.argument.call.receiver)) ∧
  eqv (v (leftSlot .demand)) (demand w.demandPort w.selected.head.head.first)

/-- The assigned ordinary values may be arbitrary regular models, as in
the inherited C640 bridge, but the terms that anchor them refer to the
actual normalized receiver and independently certified original spans. -/
theorem checked_anchored_original_models (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654)
    (accepted : checkCombined files q ⟨.elected p,some w⟩ = true)
    (v : Fin 4 → RegularVal635) (rows : GlobalRows)
    (input : FileSite → Shape → RegularVal635) (demand : FileSite → Pat → RegularVal635)
    (anchored : AnchoredValuePort p w v input demand) :
    (OriginalPortRelation p w v input demand ∧ SourceRosterRows p.inputs.source rows) ↔
      ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) v ∧
        rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
        GlobalModel w.rowEdges rows) := by
  have bridge : LeftValueMeaning v ↔ OriginalPortRelation p w v input demand := by
    simp only [LeftValueMeaning,OriginalPortRelation,anchored.1,anchored.2]
  rw [← bridge]
  exact checked_original_dictionary_models _ _ _ _ accepted _ _

/-- Data needed by later original semantic instantiations of the anchored
value bridge is recovered for every accepted real dictionary. A private
row cannot be made the selected dictionary by modifying the packet. -/
theorem accepted_value_anchor_origins (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (w : GroundDict654)
    (accepted : checkCombined files q ⟨.elected p,some w⟩ = true) :
    WindowInOriginal files p.inputs.source.argument.call.receiver.emit.toUTF8 w.actualPort ∧
    WindowInOriginal files w.selected.head.head.first.emit.toUTF8 w.demandPort ∧
    w.selected.head ∈ p.inputs.source.loaded ∧ visibleBinder w.selected.head ∧
    p.decision = .kept w.selected.head := by
  obtain ⟨typed,⟨h,_,pick,single,_,_,_,_,_,actual,_,demand,_,_⟩⟩ :=
    (check_combined_clean_exact _ _ _ _).mp accepted
  have listed : w.selected ∈ visibleForHead p.inputs h := by rw [single]; exact List.mem_cons_self
  obtain ⟨mem,good⟩ := List.mem_filter.mp listed
  have tag := Bool.and_eq_true_iff.mp good
  have same : w.selected.head = h := beq_iff_eq.mp tag.2
  have sourceEq := typed.2.2.1.2.1
  have inLoaded : w.selected.head ∈ p.inputs.source.loaded := by
    rw [← sourceEq]
    exact List.mem_map.mpr ⟨w.selected,mem,rfl⟩
  have vis : visibleBinder w.selected.head := by
    cases seen : w.selected.head.head.visibility with
    | privateChild =>
      have yes : w.selected.head.head.visibility.visible = true := tag.1
      rw [seen] at yes
      contradiction
    | band => exact Or.inl seen
    | publicChild => exact Or.inr seen
  exact ⟨actual,demand,inLoaded,vis,same.symm ▸ pick⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
