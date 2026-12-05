import JointIntroduction659
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryNegative657

open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I125Upper643

namespace C659

/-- The where-cycle explanation takes priority. A root or ordinary
strict-cycle explanation is a separate disjunct when no where-cycle
exists. None of these predicates makes row satisfiability a selector. -/
def K2Explanation659 (p : WhereInput654) : Prop :=
  (∃ c ∈ p.visible, WhereCycleWritten c.1 p.receiver c.2) ∨
  ((∀ c ∈ p.visible, ¬ WhereCycleWritten c.1 p.receiver c.2) ∧
    (RootK2Written p.receiver ∨ OrdinaryK2Written p.receiver (p.visible.map Prod.fst)))

theorem k2_where_explanation_exact659 (p : WhereInput654) :
    WhereElectionWritten p.receiver p.visible .rejectedK2 ↔ K2Explanation659 p := by
  simp [WhereElectionWritten,K2Explanation659,ElectionPlainWritten]

def stagedNoDictionary659 (p : ScopedTypedWhere654) (t : ReleaseTokens654) : FinalView655 :=
  stagedOrdinaryView656 ⟨⟨.elected p,none⟩,some t⟩

theorem original_k2_has_prior_release_and_graph659
    {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {p : ScopedTypedWhere654}
    (front : FrontierWritten655 files q f)
    (ordinary : upperEnvelopeMarker f.parts.receiver = false)
    (typed : TypedElectionWritten files q p) (k2 : p.decision = .rejectedK2) :
    K2Explanation659 p.inputs ∧
      ∃ t, ReleaseTokensWritten files p.prelude t ∧
        runJoint files q =
          some ⟨stagedNoDictionary659 p t,some (makeGraph p.inputs.source)⟩ := by
  have election := typed.2.2.2.2.2
  rw [k2] at election
  refine ⟨(k2_where_explanation_exact659 _).mp election,?_⟩
  have notKept : ∀ h, p.decision ≠ .kept h := by simp [k2]
  obtain ⟨t,bytes,old⟩ := original_nonselected_ordinary_lifts657 front ordinary typed notKept
  have exactOld : runFinalView655 files q = some (stagedNoDictionary659 p t) := old
  exact ⟨t,bytes,joint_from_actual_old_read659 exactOld rfl⟩

theorem checked_k2_keeps_source_row_while_explaining_rejection659
    {files : List OriginalFile} {q : OriginalOccurrence} {p : ScopedTypedWhere654}
    {t : ReleaseTokens654} {g : SharedGraph} (k2 : p.decision = .rejectedK2)
    (checked : checkJoint files q ⟨stagedNoDictionary659 p t,some g⟩ = true) :
    K2Explanation659 p.inputs ∧ ReleaseTokensWritten files p.prelude t ∧
      GraphWritten files q g ∧ g = makeGraph p.inputs.source := by
  have outcome := (checked_joint_exact659 _ _ _).mp checked
  have got := (joint_report_exact659 _ _ _).mpr outcome
  have oldChecked : runFinalView655 files q = some (stagedNoDictionary659 p t) := by
    have erase := congrArg (Option.map JointReport.decision) got
    rwa [joint_preserves_previous659] at erase
  have report : OriginalObservationWritten files q ⟨⟨.elected p,none⟩,some t⟩ :=
    ((staged_ordinary_observation_exact656).mp oldChecked).2
  have caseProof : TypedElectionWritten files q p := report.1.1
  have election := caseProof.2.2.2.2.2
  rw [k2] at election
  obtain ⟨t',eq,bytes⟩ := report.2
  cases Option.some.inj eq
  have attach := outcome.2
  change RowExtensionWritten files q (stagedNoDictionary659 p t) (some g) at attach
  change (∃ x, some g = some x ∧ GraphWritten files q x) at attach
  obtain ⟨g',eq',w⟩ := attach
  cases Option.some.inj eq'
  exact ⟨(k2_where_explanation_exact659 _).mp election,bytes,w,
    (independent_graph_is_unique659 caseProof.2.2.1.1 _).mp w⟩

/-- The original visible cycle-carrying head cannot be dropped from the
joint graph. The witness links the authored ordinary inspection to its
physical row receipt without treating the row as an ordinary value. -/
theorem accepted_k2_cycle_has_physical_receipt659
    {files : List OriginalFile} {q : OriginalOccurrence} {p : ScopedTypedWhere654}
    {t : ReleaseTokens654} {g : SharedGraph}
    (checked : checkJoint files q ⟨stagedNoDictionary659 p t,some g⟩ = true)
    (k2 : p.decision = .rejectedK2) :
    (∃ h ws, (h,ws) ∈ p.inputs.visible ∧ WhereCycleWritten h p.inputs.receiver ws ∧
      physicalReceipt p.inputs.source.argument h ∈ g.receipts) ∨
    ((∀ c ∈ p.inputs.visible, ¬ WhereCycleWritten c.1 p.inputs.receiver c.2) ∧
      (RootK2Written p.inputs.receiver ∨ OrdinaryK2Written p.inputs.receiver (p.inputs.visible.map Prod.fst))) := by
  obtain ⟨why,_,_,same⟩ := checked_k2_keeps_source_row_while_explaining_rejection659 k2 checked
  rcases why with ⟨⟨h,ws⟩,visible,cycle⟩ | plain
  · have got := (joint_report_exact659 _ _ _).mpr ((checked_joint_exact659 _ _ _).mp checked)
    have old : runFinalView655 files q = some (stagedNoDictionary659 p t) := by
      have erase := congrArg (Option.map JointReport.decision) got
      rwa [joint_preserves_previous659] at erase
    have report : OriginalObservationWritten files q ⟨⟨.elected p,none⟩,some t⟩ :=
      ((staged_ordinary_observation_exact656).mp old).2
    have w : TypedElectionWritten files q p := report.1.1
    obtain ⟨r,mem,rh,_,_⟩ := (visible_where_candidate_exact _ _ _).mp visible
    have inSource : h ∈ p.inputs.source.loaded := by
      rw [← w.2.2.1.2.1]
      exact List.mem_map.mpr ⟨r,mem,rh⟩
    left
    refine ⟨h,ws,visible,cycle,?_⟩
    rw [same]
    exact List.mem_map_of_mem inSource
  · exact Or.inr plain

#print axioms accepted_k2_cycle_has_physical_receipt659
#print axioms k2_where_explanation_exact659
#print axioms original_k2_has_prior_release_and_graph659
#print axioms checked_k2_keeps_source_row_while_explaining_rejection659
end C659
