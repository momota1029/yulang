import Yulang.GeneralDeclarativeI65I74SurfaceA2I119AcceptedOrigins623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Roster623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

set_option maxHeartbeats 1000000 in
private theorem realized_next_selection_trace623 {f : File} {q : Nat} {c : Claim} {w : Wire}
    (h : realize f q = some (c,w)) :
    ∃ call : Call, ∃ name tag : String, ∃ impl : Imp, ∃ role : Role, ∃ text : String,
      f[q]? = some (.call call) ∧ f[w.afterHead]? = some (.enum name tag) ∧
      ImpAt f c.downstream impl ∧ roleOf f impl.role = some role ∧
      impl.body = .string text ∧
      ((!impl.children.isEmpty || impl.output.isSome || impl.method != role.method ||
        role.assoc.isSome || role.returns != "str") ≠ true) ∧
      selected (roster f (.next call.method name)) = some c.downstream ∧
      w.nextTape = roster f (.next call.method name) := by
  unfold realize at h
  repeat' (first
    | contradiction
    | (simp (config := { failIfUnchanged := true }) only
        [Option.bind_eq_bind,Option.bind_eq_some_iff] at h)
    | split at h
    | obtain ⟨_,_,h⟩ := h)
  all_goals
    exact ⟨_,_,_,_,_,_,by assumption,by assumption,by (unfold ImpAt; assumption),
      by assumption,by assumption,by assumption,by assumption,rfl⟩

/-- The downstream match is an independent ordinary authored match at
the nominal item reached by the newly solved receiver. Losing seats
remain in the exact authored order just as in the other three uses. -/
theorem checked_fresh_downstream_selection623
    {bytes : ByteArray} {f : File} {q : Nat} {c : Claim} {w : Wire}
    (src : CanonicalSource bytes f q) (ok : checkOriginal bytes q c w = true) :
    ∃ call : Call, ∃ name tag : String, ∃ impl : Imp, ∃ role : Role, ∃ text : String,
      f[q]? = some (.call call) ∧ f[w.afterHead]? = some (.enum name tag) ∧
      w.writes.getLast?.map Write.value = some w.afterHead ∧ w.beforeHead = none ∧
      ImpAt f c.downstream impl ∧ UniqueRoleAt f impl.role role ∧ impl.body = .string text ∧
      impl.children = [] ∧ impl.output = none ∧ impl.method = role.method ∧
      role.assoc = none ∧ role.returns = "str" ∧
      Wins f (.next call.method name) c.downstream ∧
      OrderedExact f (.next call.method name) w.nextTape := by
  have run : (decode bytes >>= fun g => realize g q) = some (c,w) := of_decide_eq_true ok
  rw [canonical_original_byte_ingress_holds623 bytes f q src] at run
  change realize f q = some (c,w) at run
  obtain ⟨call,n,t,d,r,s,hcall,he,hd,hr,hs,gate,chosen,tape⟩ := realized_next_selection_trace623 run
  have ⟨⟨⟨⟨ch,o⟩,m⟩,a⟩,ret⟩ :
      (((d.children = [] ∧ d.output = none) ∧ d.method = r.method) ∧ r.assoc = none) ∧ r.returns = "str" := by
    simpa [Bool.or_eq_false_iff,Bool.not_eq_false',bne_eq_false_iff_eq,and_assoc] using gate
  have unique := (role_lookup_matches_authored_position623 f d.role r).mp hr
  have win := (selected_roster_matches_source623 f (.next call.method n) c.downstream).mp chosen
  have precise : OrderedExact f (.next call.method n) w.nextTape := by
    rw [tape]
    exact roster_matches_authored_order623 f _
  obtain ⟨pre,post,_,_,_⟩ := checked_ground_endpoint_is_the_applied_root_write623 src ok
  exact ⟨call,n,t,d,r,s,hcall,he,post,pre,hd,unique,hs,ch,o,m,a,ret,win,precise⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
