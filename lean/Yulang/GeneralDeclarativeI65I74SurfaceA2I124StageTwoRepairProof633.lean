import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairCanonical633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairReverseRun633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

/-- Reverse implication at the actual UTF-8 byte boundary. An accepted
report and full physical wire recover a canonical original, the raw
source evidence, the independent ordinary result, and both positions. -/
theorem repaired_stage_two_reverse633 (bytes : ByteArray) (q : Nat) (c : NewReport) (w : MultiWire)
    (accepted : checkMultiStageTwoRepairI124 bytes q c w = true) :
    ∃ f p x l r, CanonicalMulti bytes q f ∧ RawMulti f p x l r ∧
      MultiReportWritten f x l r c ∧ MultiPositionsWritten f l r w := by
  obtain ⟨f,decoded,run⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true accepted)
  obtain ⟨eq,p,x,l,r,raw,rep,ports⟩ := repaired_run_recovers_raw633 run
  refine ⟨f,p,x,l,r,?_,raw,rep,ports⟩
  rw [eq]
  exact decoded_trial_source_is_canonical633 decoded

/-- Both directions of the separately fixed, owner-approved I-124 stage-2
repair. This is the frozen two-ordinary-position, single-release and
single-projection slice, not a claim of general Yulang parser or solver
completeness. The old independently refuted goal remains untouched. -/
theorem scoped_two_ordinary_structural_inputs_repaired_holds633 :
    ScopedTwoOrdinaryStructuralInputsRepairedI124 := by
  intro bytes q
  exact ⟨repaired_stage_two_forward633 bytes q,repaired_stage_two_reverse633 bytes q⟩

/-- On the actual current principal-view class of every accepted source,
the two K2 return-path quantifier orders coincide. This does not choose a
language-wide quantifier order or quantify over unnormalized bound graphs. -/
theorem accepted_repaired_principal_readings_agree633 {bytes : ByteArray} {q : Nat}
    {c : NewReport} {w : MultiWire}
    (accepted : checkMultiStageTwoRepairI124 bytes q c w = true) :
    ∃ f, decodeTrial bytes = some f ∧
      ∀ n, PerModelReturn f.shadow n ↔ CommonReturn f.shadow n := by
  obtain ⟨f,decoded,run⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true accepted)
  obtain ⟨_,p,x,_,_,raw,_,_⟩ := repaired_run_recovers_raw633 run
  obtain ⟨z,_,_⟩ := rawProducer_constructs_legacy raw.2.1
  exact ⟨f,decoded,fun n => repaired_principal_readings_agree f.shadow (expectedRead f.shadow z) rfl n⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
