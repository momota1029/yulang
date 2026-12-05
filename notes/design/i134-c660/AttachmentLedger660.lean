import VisibilityLedger660

open C659 C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C660

/-- A checked value has a physical graph exactly in the typed ordinary
branch. The optional graph is not another role-election input. -/
theorem admitted_graph_iff_typed_result660
    {files : List OriginalFile} {q : OriginalOccurrence} {j : JointReport}
    (checked : checkJoint files q j = true) :
    j.rows = (ordinaryTyped j.decision).map (fun p => makeGraph p.inputs.source) := by
  have exactOld := (joint_report_exact659 _ _ _).mpr ((checked_joint_exact659 _ _ _).mp checked)
  obtain ⟨v,_,shape⟩ := Option.map_eq_some_iff.mp exactOld
  cases shape
  rw [ordinary_typed_recovers_source_input660]
  cases a : ordinaryTyped v <;> simp

theorem checked_rows_equiv_raw_original660
    {files : List OriginalFile} {q : OriginalOccurrence} {j : JointReport} {g : SharedGraph}
    (checked : checkJoint files q j = true) :
    j.rows = some g ↔ (ordinaryTyped j.decision).isSome = true ∧ GraphWritten files q g := by
  constructor
  · intro ready
    cases typed : ordinaryTyped j.decision with
    | none =>
      rw [admitted_graph_iff_typed_result660 checked,typed] at ready
      contradiction
    | some p =>
      obtain ⟨g',got,_,proof,_,_,_⟩ := checked_ordinary_visibility_ledger660 checked typed
      have e := Option.some.inj (got.symm.trans ready)
      exact ⟨rfl,e ▸ proof⟩
  · rintro ⟨enabled,orig⟩
    cases typed : ordinaryTyped j.decision with
    | none => simp [typed] at enabled
    | some p =>
      obtain ⟨g',got,written,proof,_,_,_⟩ := checked_ordinary_visibility_ledger660 checked typed
      have f := (make_graph_exact659 _ _ _).mpr proof
      have t := (make_graph_exact659 _ _ _).mpr orig
      exact got.trans (congrArg some (Option.some.inj (f.symm.trans t)))

theorem prior_upper_never_claims_ordinary_rows660 {files : List OriginalFile}
    {q : OriginalOccurrence} {j : JointReport} {p : AttestedPriority655}
    {u : UpperAnswer655}
    (checked : checkJoint files q j = true) (ruling : j.decision.ruling = .prior p)
    (branch : p.retained.priority = .upper u) : j.rows = none := by
  rw [admitted_graph_iff_typed_result660 checked]
  simp [ordinaryTyped,ruling,branch]

theorem original_static_fault_never_claims_ordinary_rows660 {files : List OriginalFile}
    {q : OriginalOccurrence} {j : JointReport} {p : AttestedPriority655}
    {o : OriginalObservation654} {fault : OriginalStatic654}
    (checked : checkJoint files q j = true) (ruling : j.decision.ruling = .prior p)
    (branch : p.retained.priority = .role o)
    (diagnosed : o.result.judgment = .staticRejected fault) : j.rows = none := by
  rw [admitted_graph_iff_typed_result660 checked]
  simp [ordinaryTyped,ruling,branch,diagnosed]

#print axioms admitted_graph_iff_typed_result660
#print axioms checked_rows_equiv_raw_original660
#print axioms prior_upper_never_claims_ordinary_rows660
#print axioms original_static_fault_never_claims_ordinary_rows660
end C660
