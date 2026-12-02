import Yulang.GeneralDeclarativeI65I74SurfaceGroupedLinkEvidence593
import Yulang.GeneralDeclarativeI65I74SurfaceRoutedK2LinkActual592

/-! Finite link attestation can be attached to an already-reached K2
probe. It does not establish routing from supplied archived packets. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Composed593

open Lexical592 S2 S2.S3
open S2.RecursivePrincipal582 S2.RecursivePrincipal582.SolvedWhere583
open S2.RecursivePrincipal582.RootRouting584

def probeCallSites (q : Nat) (a : ItemOrigin) : List Address :=
  (q,.receiverSource) ::
    (match a with
    | .writtenEnum .. => []
    | .earlierReturn i .. => [(i,.selfCallee),(i,.selfArgument)])

def probeWhereSites (b : Probe) : List Address :=
  [(b.receipt.parent.source,.whereRole),(b.receipt.parent.source,.whereBinder)]

theorem verified_probe_pair_preserves_the_original_where_receipt
    {f : File} {q : Nat} {c : Call} {t u : Tape} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {b : Probe} {chunk : Pieces}
    (receipt : ProbeLinkReceipt f q c t p st a s b)
    (hot : check f q t [probeCallSites q p.call.item,probeWhereSites b] chunk = true)
    (cold : check f q u [probeCallSites q p.call.item,probeWhereSites b] chunk = true) :
    ProbeLinkReceipt f q c u p st a s b := by
  have l (addr : Address) (mem : addr ∈ probeCallSites q p.call.item) :=
    common_verified_piece_preserves_fiber hot cold List.mem_cons_self mem
  have r (addr : Address) (mem : addr ∈ probeWhereSites b) :=
    common_verified_piece_preserves_fiber hot cold (List.mem_cons_of_mem _ List.mem_cons_self) mem
  have receiver := l (q,.receiverSource) List.mem_cons_self
  have whereRole := r (b.receipt.parent.source,.whereRole) List.mem_cons_self
  have whereBinder := r (b.receipt.parent.source,.whereBinder)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have self : ReceiverSelfLinks u p.call.item := by
    have old := receipt.receiverSelfLinks
    cases caseItem : p.call.item with
    | writtenEnum i name tag => trivial
    | earlierReturn i name param arg =>
      have ce := l (i,.selfCallee) (by simp [probeCallSites,caseItem])
      have ar := l (i,.selfArgument) (by simp [probeCallSites,caseItem])
      simpa [ReceiverSelfLinks,caseItem,←ce,←ar] using old
  exact ⟨receipt.writtenSolvedProbe,receipt.originalWhere,receipt.actualStaticWhere,
    whereRole.symm.trans receipt.actualRoleLink,whereBinder.symm.trans receipt.actualBinderLink,
    receiver ▸ receipt.actualReceiver,self,receipt.distinctPhysicalSlots⟩

def probeBinder (b : Probe) : Link :=
  ⟨b.receipt.parent.source,.whereBinder,b.receipt.parent.source⟩

theorem removing_the_checked_probe_binder_loses_the_local_check
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {b : Probe} {chunk : Pieces}
    (receipt : ProbeLinkReceipt f q c t p st a s b)
    (hot : check f q t [probeCallSites q p.call.item,probeWhereSites b] chunk = true) :
    check f q (dropOneLink t (probeBinder b))
      [probeCallSites q p.call.item,probeWhereSites b] chunk = false := by
  cases cert : check f q (dropOneLink t (probeBinder b))
      [probeCallSites q p.call.item,probeWhereSites b] chunk with
  | false => rfl
  | true =>
    have h := common_verified_piece_preserves_fiber hot cert
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (p := (b.receipt.parent.source,.whereBinder))
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have present : probeBinder b ∈ (dropOneLink t (probeBinder b)).links := by
      apply target_in_lexical_fiber_iff.mp
      rw [←h,receipt.actualBinderLink]
      exact List.mem_cons_self
    exact False.elim ((of_decide_eq_true (List.mem_filter.mp present).2) rfl)

theorem actual_recursive_showpack_certifies_two_groups_and_rejects_one_deleted_binder :
    ∃ (st : Stage) (out : Routing) (b : Probe),
      let t := Emit574.emittedTape Third575.thirdFile 10
      let xs := probeCallSites 10 Third575.thirdTypedPrefix.call.item
      let ys := probeWhereSites b
      let cert := record Third575.thirdFile 10 t [xs,ys]
      routeWrittenSolvedRoot t = some out ∧ out.outcome = .reachedK2 [b] ∧
      b.receipt.parent.registryOrdinal = 2 ∧ b.fromSlot = 43 ∧ b.targetSlot = 36 ∧
      join (record Third575.thirdFile 10 t [xs]) (record Third575.thirdFile 10 t [ys]) = some cert ∧
      check Third575.thirdFile 10 t [xs,ys] cert = true ∧
      ProbeLinkReceipt Third575.thirdFile 10 Third575.thirdCall t Third575.thirdTypedPrefix st
        (componentOfPrefix Third575.thirdTypedPrefix Positive575.loopTyping)
        (fromKnownCache (componentOfPrefix Third575.thirdTypedPrefix Positive575.loopTyping)) b ∧
      routeWrittenSolvedRoot (dropOneLink t (probeBinder b)) = some out ∧
      check Third575.thirdFile 10 (dropOneLink t (probeBinder b)) [xs,ys] cert = false := by
  obtain ⟨st,out,b,routed,outcome,registry,receipt⟩ :=
    actual_recursive_showpack_result_has_an_exact_routed_k2_lexical_receipt
  have whereAt := receipt.writtenSolvedProbe
  refine ⟨st,out,b,routed,outcome,registry,whereAt.2.2.1.trans rfl,
    whereAt.2.2.2.2.1.trans rfl,join_records ..,record_passes ..,?_,?_,?_⟩
  · exact verified_probe_pair_preserves_the_original_where_receipt receipt (record_passes ..)
      (record_passes ..)
  · exact (actual_solved_root_router_ignores_the_recorded_link_field _ _).trans routed
  · exact removing_the_checked_probe_binder_loses_the_local_check receipt (record_passes ..)

end Composed593
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
