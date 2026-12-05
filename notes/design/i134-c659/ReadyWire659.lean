import DecisionJoin659
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalValue654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

def readyOn (v : FinalView655) : Option (ScopedTypedWhere654 × ReadyWhereDict654) := do
  let .prior p := v.ruling | none
  let .role o := p.retained.priority | none
  let .elected j := o.result.judgment | none
  let d ← o.result.ready
  return (j,d)

theorem same_original_ready659 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (w : FinalViewWritten655 files q v)
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654} (ready : readyOn v = some (p,d)) :
    (∃ t, OriginalObservationWritten files q ⟨⟨.elected p,some d⟩,t⟩) ∧
    ordinaryInput v = some p.inputs.source := by
  cases rule : v.ruling with
  | delayed e => simp [readyOn,rule] at ready
  | prior r =>
    have hw := w.1
    rw [rule] at hw
    have ret : AttestedPriorityWritten655 files q r := hw
    obtain ⟨f,front,claim,_⟩ := ret.1
    cases shape : r.retained.priority with
    | upper a => simp [readyOn,rule,shape] at ready
    | role o =>
      rw [shape] at claim
      have ob : OriginalObservationWritten files q o := claim.2
      cases judge : o.result.judgment with
      | staticRejected diag => simp [readyOn,rule,shape,judge] at ready
      | elected x =>
        cases existsReady : o.result.ready with
        | none => simp [readyOn,rule,shape,judge,existsReady] at ready
        | some y =>
          have eq : x = p ∧ y = d := by simpa [readyOn,rule,shape,judge,existsReady] using ready
          obtain ⟨rfl,rfl⟩ := eq
          refine ⟨⟨o.release,?_⟩,by simp [ordinaryInput,rule,shape,judge]⟩
          have same : o = ⟨⟨.elected x,some y⟩,o.release⟩ := by
            cases o with
            | mk r tokens =>
              cases r
              cases judge
              cases existsReady
              rfl
          exact same ▸ ob

def readyLocalRow : ReadyWhereDict654 → Receipt
  | .string s => s.row
  | .nominal s => s.row

theorem ready_wire_selection_and_old_row659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654} (w : ReadyDictionaryWritten files q p d) :
    d.selected ∈ p.inputs.rows ∧ (readyLocalRow d) = makeReceipt p.inputs.source.argument d.selected.head := by
  cases d with
  | string s =>
    obtain ⟨h,_,_,visible,_,_,_,row,_⟩ := w
    have yes : s.selected ∈ visibleForHead p.inputs h := by simp [visible]
    exact ⟨(List.mem_filter.mp yes).1,row⟩
  | nominal s =>
    obtain ⟨h,_,_,visible,_,_,_,row,_⟩ := w
    have yes : s.selected ∈ visibleForHead p.inputs h := by simp [visible]
    exact ⟨(List.mem_filter.mp yes).1,row⟩

/-- A genuine ready ordinary dictionary remains precisely the old
value wire, while its selected head is matched to a physical receipt in
the shared row graph. The two solver problems are not conflated. -/
theorem verified_ready_wire_and_physical_receipt659 {files : List OriginalFile} {q : OriginalOccurrence}
    {jr : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q jr = true) (ready : readyOn jr.decision = some (p,d)) :
    ∃ g c t, jr.rows = some g ∧ c ∈ g.receipts ∧
      ReceiptWritten p.inputs.source.argument d.selected.head c ∧
      c.edges.map Edge.constraint = (readyLocalRow d).edges.map Edge.constraint ∧
      g.flows = d.rowProblem ∧ OriginalValuePairWritten files p d ∧
      OriginalObservationWritten files q ⟨⟨.elected p,some d⟩,t⟩ := by
  obtain ⟨old,rows⟩ := (checked_joint_exact659 _ _ _).mp checked
  obtain ⟨⟨tokens,ob⟩,inp⟩ := same_original_ready659 old ready
  have typed : TypedElectionWritten files q p := ob.1.1
  have dr : ReadyDictionaryWritten files q p d := ob.1.2
  have ingress := typed.2.2.1.1
  have order : p.inputs.rows.map (·.head) = p.inputs.source.loaded := typed.2.2.1.2.1
  obtain ⟨membership,oldRow⟩ := ready_wire_selection_and_old_row659 dr
  have head : d.selected.head ∈ p.inputs.source.loaded := order ▸ List.mem_map.mpr ⟨d.selected,membership,rfl⟩
  have extra : ∃ g, jr.rows = some g ∧ GraphWritten files q g := by
    simpa [RowExtensionWritten,inp] using rows
  obtain ⟨g,chosen,wg⟩ := extra
  have read := (independent_graph_is_unique659 ingress g).mp wg
  subst g
  have pair := original_ready_value_pair dr
  refine ⟨makeGraph p.inputs.source,physicalReceipt p.inputs.source.argument d.selected.head,tokens,chosen,?_,?_,?_,?_,pair,ob⟩
  · exact List.mem_map.mpr ⟨d.selected.head,head,rfl⟩
  · exact (physical_receipt_exact659 _ _ _).mp rfl
  · rw [oldRow]
    exact physical_constraints_unchanged659 _ _
  · exact (shared_graph_preserves_order659 p.inputs.source).trans pair.2.2.2.2.2.symm

#print axioms same_original_ready659
#print axioms verified_ready_wire_and_physical_receipt659
end C659
