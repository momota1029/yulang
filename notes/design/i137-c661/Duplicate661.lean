import Literal661

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

/-- The old written membership relation accepts the repeated fault.
The new independent, ordered root relation rejects it, not merely its
executable equality check. Both conclusions concern the exact old bundle. -/
theorem exact_duplicate_boundary661 :
    I136.ResultWritten651 I136.auditFiles651 I136.auditSite651
      (.staticRejected [I136.auditFault651,I136.auditFault651]) ∧
    ¬ DiagnosticWritten I136.auditFiles651 I136.auditSite651
      [I136.auditFault651,I136.auditFault651] := by
  constructor
  · obtain ⟨p,s,st,o,ne,m,w⟩ := I136.audit_exact_application651.2.1
    have same (d : MethodFault) :
        d ∈ [I136.auditFault651,I136.auditFault651] ↔ d ∈ [I136.auditFault651] := by simp
    exact ⟨p,s,st,o,List.cons_ne_nil _ _,fun e => (same e).trans (m e),
      fun e me => w e ((same e).mp me)⟩
  · intro bogus
    obtain ⟨p,s,st,_,_,order,_⟩ := bogus
    have copied := (original_order_exact _ _ _).mpr ⟨p,s,st,order⟩
    have exactOld := (original_order_exact _ _ _).mpr
      ⟨I136.auditPack651,I136.auditRoster651,I136.audit_original_static_written651,
        (ordered_exact _ _).mp I136.audit_fault_exact651⟩
    have seq := Option.some.inj (copied.symm.trans exactOld)
    have size : (2 : Nat) = 1 := congrArg List.length seq
    omega

#print axioms exact_duplicate_boundary661

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
