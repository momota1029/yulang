import Audit.I136C651LiteralStatic

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
set_option maxRecDepth 9000
set_option maxHeartbeats 12000000


private theorem read_from_receipts651 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : PackedEntry) (s : LoadedMethods) (ds : List MethodFault)
    (hp : lexicalPack files q = some p) (hs : readLoadedMethods p = some s)
    (hw : LoadedTokenWindowsWritten files s) (found : methodFaults s = some ds) :
    readMethodFaults files q = some ds := by
  have checked : s.tokens.all (checksName files) = true :=
    List.all_eq_true.mpr fun n hn => (checks_name_exact files n).mpr (hw n hn)
  simp only [readMethodFaults,Option.bind_eq_bind,hp,hs,Option.bind_some,checked,ite_true,found]

private theorem audit_written_fault651 : MethodFaultWritten auditRoster651 auditFault651 :=
  ((faults_sound_complete auditRoster651 [auditFault651] audit_fault_exact651).2 auditFault651).mp
    List.mem_cons_self

private theorem audited_forward651 :
    ∃ o, ResultWritten651 auditFiles651 auditSite651 o ∧ checkPilot651 auditFiles651 auditSite651 o = true :=
  ((scoped_diagnostic_occurrence_holds651 auditFiles651 auditSite651).1
    auditPack651 auditRoster651 audit_original_static_written651).mp
      (Or.inr ⟨audit_occurrence_written651,auditFault651,audit_written_fault651⟩)

private theorem audited_scan651 : readMethodFaults auditFiles651 auditSite651 = some [auditFault651] :=
  read_from_receipts651 auditFiles651 auditSite651 auditPack651 auditRoster651 [auditFault651]
    ((lexical_pack_exact auditFiles651 auditSite651 auditPack651).mpr audit_lexical_pack651)
    ((read_loaded_methods_exact auditPack651 auditRoster651).mpr audit_roster_written651)
    audit_tokens_written651 audit_fault_exact651

private theorem audited_checked651 :
    checkPilot651 auditFiles651 auditSite651 (.staticRejected [auditFault651]) = true :=
  (check651_diagnostic_iff auditFiles651 auditSite651 [auditFault651]).mpr
    ⟨(check650_diagnostic_iff auditFiles651 auditSite651 [auditFault651]).mpr
        ⟨List.cons_ne_nil _ _,audited_scan651⟩,
     (guard_exact auditFiles651 auditSite651 auditPack651 audit_lexical_pack651).mpr
        audit_occurrence_written651⟩

theorem audit_exact_application651 :
    (∃ o, ResultWritten651 auditFiles651 auditSite651 o ∧ checkPilot651 auditFiles651 auditSite651 o = true) ∧
      ResultWritten651 auditFiles651 auditSite651 (.staticRejected [auditFault651]) ∧
      checkPilot651 auditFiles651 auditSite651 (.staticRejected [auditFault651]) = true :=
  ⟨audited_forward651,reverse651 auditFiles651 auditSite651 (.staticRejected [auditFault651])
    audited_checked651,audited_checked651⟩

#print axioms audit_original_static_written651
#print axioms audit_occurrence_written651
#print axioms audit_exact_application651

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136
