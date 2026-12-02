import Yulang.GeneralDeclarativeI65I74SurfaceAuthoredByteReceipt591
import Yulang.GeneralDeclarativeI65I74SurfaceStageByteCoverage591

/-! The where in a positive report is the unique static where token of
the same written root; a positive where-free root has no such token.
No dynamic child is manufactured merely because a static token exists. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1 S1.S2 S1.S2.S3
open S1.S2.S3.Acceptance589 S1.S2.S3.Runner588

def SelectedWhereAlignment (f : File) (s : Stage) (r : SelectedReport) : Prop :=
  match r.child with
  | none => ∀ w ∈ s.whereSeeds, w.registryOrdinal ≠ r.rootBody.registryOrdinal
  | some (slot,span,_) => slot = 0 ∧
    ∃ w, w ∈ s.whereSeeds ∧ WhereSeedBytes f w ∧ w.registryOrdinal = r.rootBody.registryOrdinal ∧
      w.source = r.rootBody.sourceDecl ∧ w.clauseSpan = span ∧
      ∀ v ∈ s.whereSeeds, v.registryOrdinal = r.rootBody.registryOrdinal → v = w

theorem accepted_child_matches_one_static_where_seed {f : File} {q : Nat} {c : Call} {p : TypedPrefix}
    {stage : Stage} {r : SelectedReport}
    (sc : SyntaxScope f) (receipt : ByteReceipt f q r)
    (cover : StageByteCoverage f q c p stage) : SelectedWhereAlignment f stage r := by
  obtain ⟨_,_,rootSpan,d,_,_,_,_,_,root,whereReceipt⟩ := receipt
  have rootAt := root.1
  cases report : r.child with
  | none =>
    have no : d.prereq = none := by simpa only [WrittenPrerequisite,report] using whereReceipt
    rw [SelectedWhereAlignment,report]
    change ∀ w ∈ stage.whereSeeds, w.registryOrdinal ≠ r.rootBody.registryOrdinal
    intro w hw same
    obtain ⟨source,cl,hAt,hCl,_⟩ := (cover.1 w).mp hw
    rw [same] at hAt
    have es := (lookup_impl_agrees hAt rootAt).1
    subst source
    rw [no] at hCl
    contradiction
  | some x =>
    rcases x with ⟨slot,span,child⟩
    obtain ⟨cl,ls,leaf,os,hSpan,hasCl,clToken,clInside,order,childRole,leafBody⟩ :=
      (show ∃ cl ls leaf, slot = 0 ∧ span = cl.span ∧ d.prereq = some cl ∧
        BytesAt f span (clauseText cl.value) ∧ Span.inside rootSpan span = true ∧
        span.endByte ≤ d.rhs.span.startByte ∧ leaf.roleName = cl.value.roleName ∧
        WrittenBody f child ls leaf from by simpa only [WrittenPrerequisite,report] using whereReceipt)
    obtain ⟨listHead,idx,owner⟩ := Registry578.literal_child_total sc rootAt hasCl
    let w : WhereSeed := ⟨r.rootBody.registryOrdinal,r.rootBody.sourceDecl,cl.span,idx,key r.rootBody.sourceDecl⟩
    have written : OriginalWhereSeed f w :=
      ⟨d,cl,rootAt,hasCl,rfl,Registry578.child_owner_sound owner,listHead,rfl⟩
    have mem := (cover.1 w).mpr written
    rw [SelectedWhereAlignment,report]
    change slot = 0 ∧ ∃ w, w ∈ stage.whereSeeds ∧ WhereSeedBytes f w ∧
      w.registryOrdinal = r.rootBody.registryOrdinal ∧ w.source = r.rootBody.sourceDecl ∧
      w.clauseSpan = span ∧ ∀ v ∈ stage.whereSeeds, v.registryOrdinal = r.rootBody.registryOrdinal → v = w
    exact ⟨os,w,mem,cover.2.1 _ mem,rfl,rfl,hSpan.symm,fun v hv hvOrd =>
      Shell578.original_one_where_seed_per_registry_ordinal sc ((cover.1 v).mp hv) written hvOrd⟩

theorem original_file_positive_acceptance_agrees_with_actual_stage_bytes
    {f : File} {q : Nat} {r : SelectedReport} {w : SurfaceWire}
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) :
    ∃ c t p s, CallAt f q c ∧ Emit574.emit f q = some t ∧ Lower576.lower t = some p ∧
      Lower578.lower t = some s ∧ StageByteCoverage f q c p s ∧
      ByteReceipt f q r ∧ SelectedWhereAlignment f s r := by
  have ref := (original_file_gate_iff_written_file_reference ..).mp ok
  have byte := written_reference_exposes_exact_byte_receipt ref
  obtain ⟨sc,c,_,_,_,_,call,_⟩ := ref
  obtain ⟨t,p,s,em,lo,st,cover⟩ := executable_stage_outputs_byte_backed_raw_and_where_origins f q c sc call
  exact ⟨c,t,p,s,call,em,lo,st,cover,byte,accepted_child_matches_one_static_where_seed sc byte cover⟩

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
