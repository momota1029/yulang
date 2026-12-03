import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PhysicalGap609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectBoundary609

/-! Both source-positive arms now deliver an actual lowered Packet,
a corresponding authored report and addressed fitted wire. The
unqualified report/wire checker equivalence is not asserted. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open Childless PostOutput
open InputCoordinates475 (rawAt)

private theorem acceptance_reads_that_same_independent_source_pick
    {f : File} {c : Call} {s : Pick} {a : After} (ok : I116.SourceAccepts f c s a) :
    I116.sourceHeadPick f c = some s := by
  change I116.sourceOutcome f c = .accepted s a at ok
  cases get : I116.sourceHeadPick f c with
  | none => simp [I116.sourceOutcome,get] at ok
  | some x =>
    have decision : afterPick x = .accepted s a := by simpa [I116.sourceOutcome,get] using ok
    have same : x = s := by
      cases x with
      | mk root child =>
        cases child with
        | none =>
          cases cl : root.declaration.whereClause with
          | some w => simp [afterPick,cl] at decision
          | none =>
            cases out : root.declaration.output with
            | none =>
              simp [afterPick,cl,rootDirect,out] at decision
              exact decision.1
            | some o =>
              cases shape : o.rhs with
              | outVar n => simp [afterPick,cl,rootDirect,out,writtenClosed,shape] at decision
              | named n =>
                simp [afterPick,cl,rootDirect,out,writtenClosed,shape] at decision
                exact decision.1
        | some leaf =>
          cases cl : root.declaration.whereClause with
          | none => simp [afterPick,cl] at decision
          | some w =>
            cases op : root.declaration.output with
            | none => simp [afterPick,cl,op] at decision
            | some out =>
              cases childOut : leaf.declaration.output with
              | none => simp [afterPick,cl,op,childOut] at decision
              | some lo =>
                cases old : lo.rhs with
                | outVar n => simp [afterPick,cl,op,childOut,writtenClosed,old] at decision
                | named n =>
                  cases expect : w.expected with
                  | outVar b =>
                    cases val : outputAfterWhere out w n with
                    | none => simp [afterPick,cl,op,childOut,writtenClosed,old,afterOneChild,expect,
                        afterOneChild.finishChild,val] at decision
                    | some a =>
                      simp [afterPick,cl,op,childOut,writtenClosed,old,afterOneChild,expect,
                        afterOneChild.finishChild,val] at decision
                      exact decision.1
                  | named e =>
                    by_cases equal : e = n
                    · cases val : outputAfterWhere out w n with
                      | none => simp [afterPick,cl,op,childOut,writtenClosed,old,afterOneChild,expect,
                          equal,afterOneChild.finishChild,val] at decision
                      | some v =>
                        simp [afterPick,cl,op,childOut,writtenClosed,old,afterOneChild,expect,
                          equal,afterOneChild.finishChild,val] at decision
                        exact decision.1
                    · simp [afterPick,cl,op,childOut,writtenClosed,old,afterOneChild,expect,equal] at decision
    subst x
    rfl

theorem every_i116_positive_source_has_a_prepared_packet_with_its_canonical_evidence
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Pick} {a : After}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (positive : I116.SourceAccepts f c s a) :
    ∃ packet report wire, lowerOriginalPacket b q = some packet ∧
      I116.ExactFileEvidence f q c packet report wire ∧
      I116.ExactAuthoredReport f q c s a report ∧ I116.ExactAuthoredWire f q c s a wire ∧
      ReadsPostWrites f q packet a wire.core ∧ OriginalPhysicalWire b f q c wire := by
  have pick := acceptance_reads_that_same_independent_source_pick positive
  obtain ⟨root,child⟩ := s
  cases child with
  | none =>
    obtain ⟨t,p,checked,rootEq,aEq,roster,exact⟩ :=
      i116_accepted_no_child_has_its_fitted_direct_ticket auth call pick positive
    obtain ⟨p',report,roster',_,proof,actualWire⟩ :=
      checked_childless_original_call_supplies_its_report_and_fitted_wire auth call checked
    have same := (Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))).1
    subst p'
    obtain ⟨packet,source,rawEq⟩ :=
      positive_i116_and_actual_singleton_roster_share_the_original_packet call pick roster
        exact.result.exactRoot.pre.exactRoster
    obtain ⟨written,encoding,m,fit⟩ := actualWire.fitted
    have done : ReadsPostWrites f q (packetForPrepared p q t.post.root.seat.roleOwner)
        t.after (wireOfChildlessTicket f c t).core :=
      ⟨actualWire.outputRows,actualWire.distinct,actualWire.fresh,written,encoding,m,by rwa [rawEq]⟩
    exact ⟨_,report,wireOfChildlessTicket f c t,packet,
      ⟨source,⟨t.root,none⟩,t.after,exact.independent,proof,actualWire.source,done⟩,
      by simpa only [rootEq,aEq] using proof,by simpa only [rootEq,aEq] using actualWire.source,
      by simpa only [aEq] using done,Or.inl ⟨t,checked,rfl⟩⟩
  | some leaf =>
    obtain ⟨t,checked,rootEq,aEq,p,ss,roster,exact⟩ :=
      all_i116_accepted_two_write_calls_reach_the_exact_release_ticket auth call pick positive
    obtain ⟨p',ss',report,roster',proof,wire⟩ :=
      a_checked_release_has_a_report_from_the_original_call_anchor auth call checked
    obtain ⟨same,seats⟩ := Prod.mk.inj (Option.some.inj (roster'.symm.trans roster))
    subst p'
    subst ss'
    obtain ⟨w,row,_,demand,_,_,_,_,_,_,_⟩ := exact.post.original.settled.clause
    obtain ⟨other,pre,_,_,_,_,_⟩ := demand
    let seat := t.post.plan.child.input.child.demand.parent
    have solo : rosterOriginal b q = some (p,[seat]) := by
      have oldss : ExactOriginalRoster b f q c p ss := by
        obtain ⟨other,table,run,ex⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth call
        obtain ⟨ep,es⟩ := Prod.mk.inj (Option.some.inj (run.symm.trans roster))
        subst other
        subst table
        exact ex
      have one : ss = [seat] :=
        (exact_roster_is_singleton_iff_unique_authored_seat oldss seat).mpr pre.root.only
      rw [←one]
      exact roster
    obtain ⟨packet,source,rawEq⟩ :=
      positive_i116_and_actual_singleton_roster_share_the_original_packet call pick solo pre.exactRoster
    have done : ReadsPostWrites f q (packetForPrepared p q seat.roleOwner) t.after
        (wireFromTicket f c t).core := by
      refine ⟨wire.ordered,wire.disjoint,wire.newIds,_,wire.encoded,
        postBoth p.leastModel t.post.plan.child.outputSlot t.post.plan.child.input.ctor t.post.parentSlot t.post.plan.ctor,?_⟩
      rw [rawEq]
      exact wire.fit
    exact ⟨_,report,wireFromTicket f c t,packet,
      ⟨source,t.pick,t.after,exact.independent,proof,wire.shape,done⟩,
      by simpa only [rootEq,aEq] using proof,by simpa only [rootEq,aEq] using wire.shape,
      by simpa only [aEq] using done,Or.inr ⟨t,checked,rfl⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Packet609
