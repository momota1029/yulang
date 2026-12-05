import K2Join659

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C660

def ordinaryTyped (v : FinalView655) : Option ScopedTypedWhere654 :=
  match v.ruling with
  | .prior p => match p.retained.priority with
    | .role r => match r.result.judgment with
      | .elected x => some x
      | .staticRejected _ => none
    | .upper _ => none
  | .delayed _ => none

theorem ordinary_typed_recovers_source_input660 (v : FinalView655) :
    ordinaryInput v = (ordinaryTyped v).map (·.inputs.source) := by
  cases rule : v.ruling with
  | delayed _ => simp [ordinaryInput,ordinaryTyped,rule]
  | prior r =>
    cases shape : r.retained.priority with
    | upper _ => simp [ordinaryInput,ordinaryTyped,rule,shape]
    | role rr =>
      cases judge : rr.result.judgment <;> simp [ordinaryInput,ordinaryTyped,rule,shape,judge]

theorem ordinary_typed_result_is_written660 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} {p : ScopedTypedWhere654}
    (w : FinalViewWritten655 files q v) (observed : ordinaryTyped v = some p) :
    TypedElectionWritten files q p := by
  cases rule : v.ruling with
  | delayed _ => simp [ordinaryTyped,rule] at observed
  | prior r =>
    have hw := w.1
    rw [rule] at hw
    have rW : AttestedPriorityWritten655 files q r := hw
    obtain ⟨_,_,written,_⟩ := rW.1
    cases shape : r.retained.priority with
    | upper _ => simp [ordinaryTyped,rule,shape] at observed
    | role rr =>
      rw [shape] at written
      have ob : OriginalObservationWritten files q rr := written.2
      cases j : rr.result.judgment with
      | staticRejected _ => simp [ordinaryTyped,rule,shape,j] at observed
      | elected chosen =>
        have e : chosen = p := by simpa [ordinaryTyped,rule,shape,j] using observed
        have ar := ob.1
        unfold OriginalResultWritten at ar
        rw [j] at ar
        exact e ▸ ar.1

def visibleReceiptHeads (g : SharedGraph) : List HeadRead :=
  (g.receipts.filter (fun r => r.head.head.visibility.visible)).map (·.head)

theorem graph_headers_map660 (p : InputRead) :
    (makeGraph p).receipts.map (·.head) = p.loaded := by
  simp [makeGraph,List.map_map,physicalReceipt,Function.comp_def]

theorem graph_visible_headers_map660 (p : InputRead) :
    visibleReceiptHeads (makeGraph p) = p.visible := by
  simp [visibleReceiptHeads,makeGraph,InputRead.visible,List.filter_map,List.map_map,
    physicalReceipt,Function.comp_def]

/-- Receipts verify *all loaded* heads, and the same ordered visible
projection reaches election. No-match, ambiguity and K2 remain valid
typed ordinary outputs of this theorem, not missing receipts. -/
theorem checked_ordinary_visibility_ledger660
    {files : List OriginalFile} {q : OriginalOccurrence}
    {j : JointReport} {p : ScopedTypedWhere654}
    (checked : checkJoint files q j = true) (ordinary : ordinaryTyped j.decision = some p) :
    ∃ g, j.rows = some g ∧ TypedElectionWritten files q p ∧
      GraphWritten files q g ∧ g.receipts.map (·.head) = p.inputs.source.loaded ∧
      visibleReceiptHeads g = p.inputs.visible.map Prod.fst ∧
      ∀ h ∈ p.inputs.source.loaded, h.head.visibility.visible = false →
        physicalReceipt p.inputs.source.argument h ∈ g.receipts ∧
        h ∉ p.inputs.visible.map Prod.fst := by
  obtain ⟨old,extra⟩ := (checked_joint_exact659 _ _ _).mp checked
  have written := ordinary_typed_result_is_written660 old ordinary
  have sourceEq : ordinaryInput j.decision = some p.inputs.source := by
    rw [ordinary_typed_recovers_source_input660,ordinary]
    rfl
  have orig := written.2.2.1.1
  have visible := visible_where_heads p.inputs written.2.2.1.2.1
  obtain ⟨g,got,genuine⟩ : ∃ g, j.rows = some g ∧ GraphWritten files q g := by
    simpa [RowExtensionWritten,sourceEq] using extra
  have gEq := (independent_graph_is_unique659 orig g).mp genuine
  subst g
  refine ⟨_,got,written,genuine,graph_headers_map660 _,(graph_visible_headers_map660 _).trans visible.symm,?_⟩
  intro h mem hidden
  refine ⟨List.mem_map_of_mem mem,?_⟩
  rw [visible]
  intro e
  exact Bool.noConfusion ((List.mem_filter.mp e).2.symm.trans hidden)

#print axioms ordinary_typed_recovers_source_input660
#print axioms ordinary_typed_result_is_written660
#print axioms checked_ordinary_visibility_ledger660
end C660
