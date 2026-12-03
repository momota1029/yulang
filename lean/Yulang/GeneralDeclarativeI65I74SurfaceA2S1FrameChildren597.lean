import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameScope597
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameBytes597
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileReceipt596

/-! Coherence of the independently framed original owners and the exact
associated-type receipts. This is syntax transfer, not an inference Packet. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open File596

def verifyFramedCst (b : ByteArray) (owners : List Frame) (children : List (Mark × Span)) : Option File := do
  let f ← verifyOwnerFrames b owners
  if checkS1Original f children then some f else none

theorem verifyFramedCst_iff_written_owners_and_children
    {b : ByteArray} {owners : List Frame} {children : List (Mark × Span)} {f : File} :
    verifyFramedCst b owners children = some f ↔
      AuthoredFile b f ∧ owners = rowFrames f.rows ∧ children = expectedRawOrder f := by
  unfold verifyFramedCst
  cases h : verifyOwnerFrames b owners with
  | none =>
    constructor
    · simp
    · rintro ⟨auth,heads,_⟩
      have ok := verifyOwnerFrames_iff_original_owners.mpr ⟨auth,heads⟩
      rw [h] at ok
      contradiction
  | some got =>
    change (if checkS1Original got children then some got else none) = some f ↔ _
    constructor
    · intro ok
      split at ok
      · rename_i cert
        have eq := Option.some.inj ok
        subst got
        obtain ⟨auth,heads⟩ := verifyOwnerFrames_iff_original_owners.mp h
        exact ⟨auth,heads,(s1_original_file_gate_iff.mp cert).2⟩
      · contradiction
    · rintro ⟨auth,heads,kids⟩
      have eq := Option.some.inj (h.symm.trans (verifyOwnerFrames_iff_original_owners.mpr ⟨auth,heads⟩))
      subst got
      exact ite_eq_left (s1_original_file_gate_iff.mpr ⟨auth.2.1,kids⟩)

structure LexicalTransfer where
  file : File
  owners : List Frame
  children : List (Mark × Span)

/-- Source alone supplies the scoped syntax handoff. The owner list comes
from its own framing pass, not from the parsed statement or child table. -/
def recoverLexicalTransfer (b : ByteArray) : Option LexicalTransfer := do
  let f ← decodeOriginalAssociatedFile b
  let heads ← frameOriginal b
  return ⟨f,heads,expectedRawOrder f⟩

theorem recoverLexicalTransfer_iff_original_reference {b : ByteArray} {p : LexicalTransfer} :
    recoverLexicalTransfer b = some p ↔
      AuthoredFile b p.file ∧ p.owners = rowFrames p.file.rows ∧ p.children = expectedRawOrder p.file := by
  constructor
  · intro h
    unfold recoverLexicalTransfer at h
    cases d : decodeOriginalAssociatedFile b with
    | none => simp [d] at h
    | some f =>
      have auth := authoredAssociatedDecoderSound d
      have owner := original_frames_match_all_authored_owners auth
      have eq : (⟨f,rowFrames f.rows,expectedRawOrder f⟩ : LexicalTransfer) = p := by
        simpa [d,owner] using h
      subst p
      exact ⟨auth,rfl,rfl⟩
  · rintro ⟨auth,heads,kids⟩
    have d := authoredAssociatedDecoderComplete auth
    have org := original_frames_match_all_authored_owners auth
    cases p
    simp_all [recoverLexicalTransfer]

theorem syntax_transfer_can_be_checked_again_without_any_supplied_file {b : ByteArray}
    {p : LexicalTransfer} (h : recoverLexicalTransfer b = some p) :
    verifyFramedCst b p.owners p.children = some p.file :=
  verifyFramedCst_iff_written_owners_and_children.mpr (recoverLexicalTransfer_iff_original_reference.mp h)

theorem raw_mark_within_author_owner {f : File} {m : Mark}
    (sc : SyntaxScope f) (source : SourceOrigin f m) :
    m.ownerSpan.startByte ≤ (rawSpanFor m).startByte ∧
    (rawSpanFor m).startByte ≤ (rawSpanFor m).endByte ∧
    (rawSpanFor m).endByte ≤ m.ownerSpan.endByte := by
  have valid := source_mark_inside_original_owner sc source
  by_cases tag : m.site = .whereRhs
  · obtain ⟨r,p,_,same,eq⟩ := source
    have site : p.site = .whereRhs := (congrArg Mark.site eq).symm.trans tag
    obtain ⟨s,lead⟩ := where_rhs_lead_ends_in_space same site
    have one : " ".utf8ByteSize = 1 := rfl
    have enough : m.ownerSpan.startByte + 1 ≤ m.span.startByte := by
      have st := congrArg (fun n => n.span.startByte) eq
      have os := congrArg (fun n => n.ownerSpan.startByte) eq
      change m.span.startByte = r.span.startByte+p.lead.utf8ByteSize at st
      change m.ownerSpan.startByte = r.span.startByte at os
      simp only [lead,String.utf8ByteSize_append,one] at st
      omega
    simp only [rawSpanFor,tag,ite_true]
    exact ⟨by omega,by omega,valid.2.2.1⟩
  · simpa only [rawSpanFor,tag,ite_false] using ⟨valid.1,valid.2.1,valid.2.2.1⟩

theorem member_of_exact_children_is_source {f : File} {m : Mark} {raw : Span}
    (hit : (m,raw) ∈ expectedRawOrder f) :
    SourceOrigin f m ∧ raw = rawSpanFor m := by
  obtain ⟨auth,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨(emit_origins_membership_iff f auth).mp mem,rfl⟩

theorem certified_child_rebases_to_its_independent_owner_slice
    {b : ByteArray} {owners : List Frame} {children : List (Mark × Span)} {f : File}
    {m : Mark} {raw : Span}
    (good : verifyFramedCst b owners children = some f) (hit : (m,raw) ∈ children) :
    ∃ frame, owners[m.owner]? = some frame ∧ frame.span = m.ownerSpan ∧
      frame.span.startByte ≤ raw.startByte ∧ raw.startByte ≤ raw.endByte ∧ raw.endByte ≤ frame.span.endByte ∧
      frame.raw.toByteArray.extract (raw.startByte-frame.span.startByte)
        (raw.endByte-frame.span.startByte) = (rawSpelling m).toByteArray := by
  obtain ⟨auth,headEq,childEq⟩ := verifyFramedCst_iff_written_owners_and_children.mp good
  rw [childEq] at hit
  obtain ⟨source,rfl⟩ := member_of_exact_children_is_source hit
  obtain ⟨r,p,loc,mem,eq⟩ := source
  let head : Frame := ⟨r.span,r.value.spell⟩
  have own : owners[m.owner]? = some head := by simp [headEq,rowFrames,loc,head]
  have span : head.span = m.ownerSpan := (congrArg Mark.ownerSpan eq).symm
  have safe := raw_mark_within_author_owner auth.2.1 (show SourceOrigin f m from ⟨r,p,loc,mem,eq⟩)
  have checkedFrame : frameOriginal b = some owners := by
    rw [headEq]
    exact original_frames_match_all_authored_owners auth
  have piece := frameOriginal_reads_its_original_byte_interval checkedFrame own
  have reads := source_origin_raw_bytes auth.2.1 (show SourceOrigin f m from ⟨r,p,loc,mem,eq⟩)
  change f.text.toByteArray.extract _ _ = _ at reads
  rw [←auth.1] at reads
  refine ⟨head,own,span,span.symm ▸ safe.1,safe.2.1,span.symm ▸ safe.2.2,?_⟩
  rw [←piece,ByteArray.extract_extract,span,
    Nat.add_sub_of_le safe.1,Nat.add_sub_of_le (Nat.le_trans safe.1 safe.2.1),Nat.min_eq_left safe.2.2]
  exact reads

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
