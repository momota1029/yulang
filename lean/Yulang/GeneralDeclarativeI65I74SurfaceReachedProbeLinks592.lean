import Yulang.GeneralDeclarativeI65I74SurfaceSelectedLinkReceipt592
import Yulang.GeneralDeclarativeI65I74SurfaceSourceJoint590

/-! I-114: if the real solved routing reaches a written child, its parent's
lexical links refer back to that original where. This supplies no new K2
criterion, graph edge, nominal leaf, or chosen report on the rejected arm. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3
open S2.RecursivePrincipal582 S2.RecursivePrincipal582.SolvedWhere583
open S2.RecursivePrincipal582.RootRouting584 S2.RecursivePrincipal582.Joint590

structure ProbeLinkReceipt (f : File) (q : Nat) (c : Call) (t : Tape)
    (p : TypedPrefix) (st : Stage) (a : ValueComponent) (s : Scheme) (b : Probe) : Prop where
  writtenSolvedProbe : WrittenProbe f q c a s b
  originalWhere : OriginalWhereSeed f b.receipt.parent
  actualStaticWhere : b.receipt.parent ∈ st.whereSeeds
  actualRoleLink : linksTo t b.receipt.parent.source .whereRole = [b.receipt.parent.childRoleSource]
  actualBinderLink : linksTo t b.receipt.parent.source .whereBinder = [b.receipt.parent.source]
  actualReceiver : ownerOf p.call.item ∈ linksTo t q .receiverSource
  receiverSelfLinks : ReceiverSelfLinks t p.call.item
  distinctPhysicalSlots : b.fromSlot ≠ b.targetSlot

theorem written_solved_probe_has_original_lexical_links
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {b : Probe}
    (sc : SyntaxScope f) (ca : CallAt f q c) (tape : ExactTape f q c t)
    (typedPrefix : ExactPrefix f q c t p) (stage : ExactStage f q c p st)
    (probe : WrittenProbe f q c a s b) : ProbeLinkReceipt f q c t p st a s b := by
  have seed := probe.1.1
  obtain ⟨d,cl,owner,whereCl,_,decl,listHead,_⟩ := seed
  have whole := probe.1.1
  have origin := registry_lookup_reads_actual_impl owner
  have item := typedPrefix.exactOccurrence.itemOrigin
  exact ⟨probe,whole,(stage.exactWhereSeeds _).mpr whole,
    written_where_role_is_the_only_target sc tape origin whereCl decl,
    actual_where_binds_at_its_own_impl_owner tape origin whereCl listHead,
    (typed_written_item_uses_actual_receiver_link tape ca item).1,
    typed_recursive_receiver_has_written_self_links sc tape item,probe.2.2.2.2.2.1⟩

theorem actually_reached_root_routing_probe_in_joint_replay_has_same_original_links
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {r : RecTyping}
    {st : Stage} {out : Routing} {packet : Packet} {bs : List Probe} {b : Probe}
    (sc : SyntaxScope f) (ca : CallAt f q c)
    (j : ReplayedJoint f q root c p r st out packet)
    (outcome : out.outcome = .reachedK2 bs) (member : b ∈ bs) :
    ProbeLinkReceipt f q c (Emit574.emittedTape f q) p st
      (componentOfPrefix p r) (fromKnownCache (componentOfPrefix p r)) b := by
  have all := j.fits
  rw [outcome] at all
  have computed : b ∈ out.rows.filterMap reached := all.1 ▸ member
  obtain ⟨row,seen,got⟩ := List.mem_filterMap.mp computed
  have mark : row.mark = .reachedK2 b := by
    rcases row with ⟨ordinal,src,role,receiver,point,m⟩
    cases m <;> simp [reached] at got
    cases got
    rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,read⟩ := j.exactRows row seen
  rw [mark] at read
  have hp := j.authoredPrefix
  obtain ⟨p',st',typed,_,lower,stage⟩ := Lower578.exact_lower_of_source sc ca hp.tape
  have eP := Option.some.inj (typed.symm.trans hp.executablePrefix)
  have eS := Option.some.inj (lower.symm.trans j.stage)
  subst p' st'
  exact written_solved_probe_has_original_lexical_links sc ca hp.tape hp.prefixExact stage read.2.2.2.1

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
