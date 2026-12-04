import Yulang.GeneralDeclarativeI65I74SurfaceA2I119TerminalChild623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119PostRead623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

set_option maxHeartbeats 900000 in
/-- The executable derives the consumer position and a current issuer in
a completed result, not from a caller-supplied report. -/
theorem realized_issuer_is_current623 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    c.producer = q-1 ∧ c.consumer = q ∧ w.issuer = ⟨q-1,c.root⟩ ∧ w.complete = true ∧
    w.grant.issuer = w.issuer ∧ w.grant.phase = 1 ∧
    w.grant.address = I118.address f.length c.root .parent := by
  unfold realize at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 900000 in
theorem realized_grant_is_for_its_actual_use623 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    ∃ producer consumer : Call, ∃ binding : String,
      f[c.producer]? = some (.call producer) ∧ f[q]? = some (.call consumer) ∧
      consumer.receiver = .bound binding ∧
      w.grant.useSite = useSite f q consumer binding := by
  unfold realize at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals
    exact ⟨_,_,_,by assumption,by assumption,by assumption,rfl⟩

set_option maxHeartbeats 1300000 in
theorem realized_writes_follow_both_terminal_children623 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    ∃ d : Imp, ∃ l r : Clause, ∃ out : String, ∃ rhs : Rhs,
    ∃ left right : Nat × String, ∃ ov : Nat, ∃ name tag : String,
      ImpAt f c.root d ∧ d.children = [l,r] ∧ d.output = some (out,rhs) ∧
      child f c.left l = some left ∧ child f c.right r = some right ∧
      enumOf f name = some (ov,tag) ∧ d.body = .ctor name tag ∧
      w.writes = releasedPhysicalWrites623 f c.root d l r out rhs left.1 right.1 ov := by
  unfold realize at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals
    exact ⟨_,_,_,_,_,_,_,_,_,_,by (unfold ImpAt; assumption),by assumption,by assumption,
      by assumption,by assumption,by assumption,
      by (simp only [bne_iff_ne,ne_eq,Classical.not_not] at *; assumption),rfl⟩


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
