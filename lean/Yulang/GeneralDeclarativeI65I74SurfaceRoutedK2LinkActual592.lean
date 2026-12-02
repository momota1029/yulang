import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRouteLinkErasure592
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingStatic584

/-! Apply the reached-router theorem, not just a hypothetical probe,
to the original recursive ShowPack. Positives still use a separate gate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open SurfaceA1Goal570.Positive S2 S2.S3 S2.Third575 S2.Positive575 S2.S3.Acceptance589
open S2.RecursivePrincipal582 S2.RecursivePrincipal582.Joint590
open S2.RecursivePrincipal582.SolvedWhere583 S2.RecursivePrincipal582.RootRouting584

private theorem address_projection (role : Nat) (st : Stage) :
    registryAddresses role st = (rootFlags st role).map (fun r => (r.1,r.2.1)) := by
  unfold registryAddresses rootFlags
  rw [List.map_filterMap]
  congr 1
  funext x
  obtain ⟨rg,j⟩ := x
  by_cases h : rg.declaration.role = key role <;> simp [h]

private theorem seed_has_actual_certified_where_mark
    {p : TypedPrefix} {st : Stage} {a : ValueComponent} {s : Scheme} {x : Row}
    (row : OriginalRow thirdFile 10 thirdCall 5 p st a s x)
    (ord : x.ordinal = 2) (src : x.source = 6)
    (flags : rootFlags st 5 = [(2,6,true,true)]) :
    ∃ b, x.mark = .reachedK2 b ∧ b.receipt.parent.registryOrdinal = 2 := by
  obtain ⟨rg,d,atRow,lookup,_,role,_,_,_,mark⟩ := row
  have source : LookupImpl thirdFile x.ordinal x.source captureImpl2 := by rw [ord,src]; rfl
  have same := (lookup_impl_agrees lookup source).1
  subst d
  have m : (x.ordinal,rg.source,rg.certified,rg.whereClause.isSome) ∈ rootFlags st 5 := by
    unfold rootFlags
    exact List.mem_filterMap.mpr ⟨(rg,x.ordinal),List.mem_zipIdx_iff_getElem?.mpr atRow,by simp [role]⟩
  rw [flags] at m
  have cert : rg.certified = true :=
    congrArg (fun z : Nat × Nat × Bool × Bool => z.2.2.1) (List.mem_singleton.mp m)
  cases mk : x.mark with
  | unconfirmed =>
    rw [mk] at mark
    change rg.certified = false at mark
    rw [cert] at mark
    contradiction
  | namedMismatch =>
    rw [mk] at mark
    obtain ⟨_,n,no⟩ := mark
    cases no
  | captureReady =>
    rw [mk] at mark
    obtain ⟨_,_,absent,_⟩ := mark
    cases absent
  | reachedK2 b =>
    rw [mk] at mark
    exact ⟨b,rfl,mark.2.2.2.2.1.trans ord⟩

theorem actual_recursive_showpack_result_has_an_exact_routed_k2_lexical_receipt :
    ∃ (st : Stage) (out : Routing) (b : Probe),
      routeWrittenSolvedRoot (Emit574.emittedTape thirdFile 10) = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.receipt.parent.registryOrdinal = 2 ∧
      ProbeLinkReceipt thirdFile 10 thirdCall (Emit574.emittedTape thirdFile 10)
        thirdTypedPrefix st (componentOfPrefix thirdTypedPrefix loopTyping)
        (fromKnownCache (componentOfPrefix thirdTypedPrefix loopTyping)) b := by
  obtain ⟨st,out,packet,j⟩ := real_showpack_file_gets_the_joint_receipt
  obtain ⟨sc,ca⟩ := third_has_actual_syntax_and_call
  have root : RootRole thirdFile thirdCall 5 "ShowPack" := rfl
  have em : Emit574.emit thirdFile 10 = some (Emit574.emittedTape thirdFile 10) := rfl
  obtain ⟨a,s,st',_,out',actual,_,stage',_,_,_,_,addresses,_,_⟩ :=
    actual_written_root_routes_exactly sc ca em root j.authoredPrefix
  have eqOut := Option.some.inj (actual.symm.trans j.realRoute)
  have eqStage := Option.some.inj (stage'.symm.trans j.stage)
  subst out' st'
  have flags : rootFlags st 5 = [(2,6,true,true)] := by
    have spec := actual_showpack_static_parent_is_certified
    simpa [Replay578.viaTape,em,j.stage] using spec
  have adr := addresses.trans ((address_projection 5 st).trans
    (congrArg (List.map (fun v : Nat × Nat × Bool × Bool => (v.1,v.2.1))) flags))
  obtain ⟨x,one,w⟩ := List.map_eq_singleton_iff.mp adr
  have mem : x ∈ out.rows := by rw [one]; exact List.mem_cons_self
  obtain ⟨b,m,occ⟩ := seed_has_actual_certified_where_mark (j.exactRows x mem)
    (congrArg Prod.fst w) (congrArg Prod.snd w) flags
  have read : out.rows.filterMap reached = [b] := by
    rw [one]
    rcases x with ⟨i,k,r,p,s,mark⟩
    cases m
    rfl
  have result : out.outcome = .reachedK2 [b] := by
    have h := j.fits
    cases e : out.outcome with
    | reachedK2 bs =>
      rw [e] at h
      have same : bs = [b] := h.1.trans read
      subst bs
      rfl
    | uniqueWhereFree n | noPositiveVerdict =>
      rw [e] at h
      have bad : ([b] : List Probe) = [] := read.symm.trans h.1
      cases bad
  exact ⟨st,out,b,j.realRoute,result,occ,
    actually_reached_root_routing_probe_in_joint_replay_has_same_original_links sc ca j result List.mem_cons_self⟩


theorem same_actual_k2_sites_survive_the_link_field_erasure_but_authentication_does_not :
    ∃ (out : Routing) (b : Probe),
      routeWrittenSolvedRoot thirdTape = some out ∧
      routeWrittenSolvedRoot thirdWithoutBinderLink = some out ∧
      out.outcome = .reachedK2 [b] ∧ b.fromSlot = 43 ∧ b.targetSlot = 36 ∧
      checkLinkField thirdFile thirdWithoutBinderLink = false := by
  obtain ⟨_,out,b,run,result,_,links⟩ :=
    actual_recursive_showpack_result_has_an_exact_routed_k2_lexical_receipt
  have proof := links.writtenSolvedProbe
  exact ⟨out,b,run,(actual_solved_root_router_ignores_the_recorded_link_field _ _).trans run,
    result,proof.2.2.1.trans rfl,proof.2.2.2.2.1.trans rfl,
    actual_recursive_solver_and_router_can_run_after_dropping_the_required_lexical_link.1⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
