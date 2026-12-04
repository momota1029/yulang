import Yulang.GeneralDeclarativeI65I74SurfaceA2I119OriginalSites623
import Yulang.GeneralDeclarativeI65I74SurfaceA2I119ProducerRead623

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- Given canonical input and a successful check, all three writes
and the phase-one grant point into those same original bytes. This
only extracts the source event and grant from a positive replay.
It does not assert completeness of the frozen bidirectional target. -/
theorem checked_release_uses_current_original_bytes623
    {bytes : ByteArray} {f : File} {q : Nat} {c : Claim} {w : Wire}
    (src : CanonicalSource bytes f q) (ok : checkOriginal bytes q c w = true) :
    ∃ d : Imp, ∃ l r : Clause, ∃ out : String, ∃ rhs : Rhs, ∃ binding : String, ∃ L R A : Write,
      ImpAt f c.root d ∧ d.children = [l,r] ∧ d.output = some (out,rhs) ∧
      w.writes = [L,R,A] ∧ L.origin.hi < R.origin.lo ∧ R.origin.hi < A.origin.lo ∧
      bytes.extract L.origin.lo L.origin.hi = l.emit.toUTF8 ∧
      bytes.extract R.origin.lo R.origin.hi = r.emit.toUTF8 ∧
      bytes.extract A.origin.lo A.origin.hi = rhs.emit.toUTF8 ∧
      AuthoredLiteralTerminal623 f c.left l L.value
        (match f[L.value]? with | some (.enum s _) => s | _ => "") ∧
      AuthoredLiteralTerminal623 f c.right r R.value
        (match f[R.value]? with | some (.enum s _) => s | _ => "") ∧
      bytes.extract w.grant.useSite.lo w.grant.useSite.hi = binding.toUTF8 ∧
      w.issuer = ⟨q-1,c.root⟩ ∧ w.complete = true ∧ w.grant.issuer = w.issuer ∧
      w.grant.phase = 1 ∧ w.grant.address = A.address := by
  have replay : (decode bytes >>= fun g => realize g q) = some (c,w) := of_decide_eq_true ok
  rw [canonical_original_byte_ingress_holds623 bytes f q src] at replay
  change realize f q = some (c,w) at replay
  obtain ⟨_,_,issuer,done',gid,phase,addr⟩ := realized_issuer_is_current623 replay
  obtain ⟨_,use,binding,_,callPos,receiver,grantUse⟩ := realized_grant_is_for_its_actual_use623 replay
  obtain ⟨d,l,r,out,rhs,left,right,ov,_,_,atImpl,children,output,readL,readR,_,_,writes⟩ :=
    realized_writes_follow_both_terminal_children623 replay
  have bL := (terminal_child_iff_written_literal623 f c.left l left.1 left.2).mp readL
  have bR := (terminal_child_iff_written_literal623 f c.right r right.1 right.2).mp readR
  have tl : (match f[left.1]? with | some (.enum s _) => s | _ => "") = left.2 := by
    obtain ⟨_,_,t,_,_,_,_,_,_,_,_,_,he⟩ := bL
    rw [he.1]
  have tr : (match f[right.1]? with | some (.enum s _) => s | _ => "") = right.2 := by
    obtain ⟨_,_,t,_,_,_,_,_,_,_,_,_,he⟩ := bR
    rw [he.1]
  have sb := original_release_write_sites623 src atImpl children output
  dsimp only at sb
  obtain ⟨gapL,gapR,siteL,siteR,siteA⟩ := sb
  let L : Write := ⟨I118.address f.length c.root .first,whereSite f c.root d false l,left.1⟩
  let R : Write := ⟨I118.address f.length c.root .second,whereSite f c.root d true r,right.1⟩
  let A : Write := ⟨I118.address f.length c.root .parent,outputSite f c.root d out rhs,ov⟩
  have u : bytes.extract w.grant.useSite.lo w.grant.useSite.hi = binding.toUTF8 := by
    rw [grantUse]
    exact original_release_grant_use_site623 src callPos receiver
  refine ⟨d,l,r,out,rhs,binding,L,R,A,atImpl,children,output,writes,gapL,gapR,siteL,siteR,siteA,?_,?_,u,issuer,done',gid,phase,addr⟩
  · exact tl.symm ▸ bL
  · exact tr.symm ▸ bR

open SurfaceA1Goal570 (receiverType itemType)

/-- The public byte-only entry inherits the fresh ground re-read theorem
once its file has the frozen lexical canonical form. -/
theorem checked_ground_endpoint_is_the_applied_root_write623
    {bytes : ByteArray} {f : File} {q : Nat} {c : Claim} {w : Wire}
    (src : CanonicalSource bytes f q) (ok : checkOriginal bytes q c w = true) :
    w.beforeHead = none ∧ w.writes.getLast?.map Write.value = some w.afterHead ∧
      w.affiliation = [(receiverType c.producer,itemType c.producer)] ∧
      (∀ pos, ¬ NonemptyWalk w.affiliation pos pos) ∧ w.returnPaths = [] := by
  have replay : (decode bytes >>= fun g => realize g q) = some (c,w) := of_decide_eq_true ok
  rw [canonical_original_byte_ingress_holds623 bytes f q src] at replay
  exact realized_ground_endpoint_is_the_applied_root_write623 src replay


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
