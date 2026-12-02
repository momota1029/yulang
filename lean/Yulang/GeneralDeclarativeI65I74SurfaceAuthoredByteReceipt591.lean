import Yulang.GeneralDeclarativeI65I74SurfaceLexemeCall591
import Yulang.GeneralDeclarativeI65I74SurfaceWrittenFileReference589

/-! An original-file acceptance certificate has byte-level evidence at each
reported source origin. Both numeric origins and actual written tokens
are exposed, without taking a type model or a certificate from the caller. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1 S1.S2.S3
open S1.S2.S3.Acceptance589
open S1.S2.S3.Runner588

def WrittenBody (f : File) (b : BodyOrigin) (s : Span) (d : Impl) : Prop :=
  LookupImpl f b.registryOrdinal b.sourceDecl d ∧
    (∃ row : Located Statement, f.statements[b.sourceDecl]? = some row ∧
      row.span = s ∧ row.value = .implementation d) ∧
    b.rhs = d.rhs ∧ ImplBytes f s d ∧
    BytesAt f b.rhs.span (quoted b.rhs.value)

def WrittenPrerequisite (f : File) (s : Span) (d : Impl)
    (childReport : Option (Nat × Span × BodyOrigin)) : Prop :=
  match childReport with
  | none => d.prereq = none
  | some (ord, loc, b) => ∃ cl leafSpan leaf,
      ord = 0 ∧ loc = cl.span ∧ d.prereq = some cl ∧
        BytesAt f loc (clauseText cl.value) ∧ Span.inside s loc = true ∧
        loc.endByte ≤ d.rhs.span.startByte ∧
        leaf.roleName = cl.value.roleName ∧ WrittenBody f b leafSpan leaf

def ByteReceipt (f : File) (q : Nat) (r : SelectedReport) : Prop :=
  ∃ (callRow : Located Statement) (c : Call) (rootSpan : Span) (d : Impl),
    f.statements[q]? = some callRow ∧ callRow.value = .invocation c ∧
    r.callSite = c.site ∧ BytesAt f r.callSite (CallText c) ∧ CallBytes f callRow.span c ∧
    WrittenBody f r.rootBody rootSpan d ∧ WrittenPrerequisite f rootSpan d r.child

theorem exact_body_points_to_original_bytes {f : File} {j : Nat} {b : BodyOrigin}
    (sc : SyntaxScope f) (body : BodyExact f j b) :
    ∃ s d, LookupImpl f j b.sourceDecl d ∧ WrittenBody f b s d := by
  obtain ⟨d,auth,key,rhs⟩ := body
  obtain ⟨row,loc,tag⟩ := Emit574.registry_entry_source auth
  have bp := original_impl_has_exact_source_tokens sc loc tag
  exact ⟨row.span,d,auth,key.symm ▸ auth,⟨row,loc,rfl,tag⟩,rhs,bp,rhs.symm ▸ bp.2.1⟩

theorem written_reference_exposes_exact_byte_receipt {f : File} {q : Nat}
    {r : SelectedReport} {w : SurfaceWire}
    (src : WrittenFileReference f q r w) : ByteReceipt f q r := by
  obtain ⟨sc,c,s,id,name,d,callAt,role,rootLoc,cert,marks,finite⟩ := src
  obtain ⟨row,loc,tag,call⟩ := call_at_has_exact_original_tokens sc callAt
  have site := cert.2.2.1
  have body := cert.2.2.2.2.2.1
  have child := cert.2.2.2.2.2.2
  have childW := finite.2.2.2.2.2.2
  obtain ⟨rootSpan,d',auth,root⟩ := exact_body_points_to_original_bytes sc body
  have same : d' = d := (lookup_impl_agrees auth rootLoc).1
  subst d'
  refine ⟨row,c,rootSpan,d,loc,tag,site,site.symm ▸ call.2.1,call,root,?_⟩
  cases selection : s.childOrdinal with
  | none =>
    rw [selection] at child
    have no := (show d.prereq = none ∧ w.childMarks = [] from by
      simpa only [WrittenChildCoordinates,selection,true_and] using childW.2)
    rw [child]
    exact no.1
  | some j =>
    rw [selection] at child
    obtain ⟨d',cl,b,auth',hasCl,selected,bodyCl⟩ := child
    have same : d' = d := (lookup_impl_agrees auth' rootLoc).1
    subst d'
    obtain ⟨cl',i,leaf,hasCl',leafLoc,leafRole,_⟩ := (show
      ∃ cl' i leaf, d.prereq = some cl' ∧ LookupImpl f j i leaf ∧
        leaf.roleName = cl'.value.roleName ∧
        w.childMarks.map Prod.fst = WrittenOrdinals f cl'.value.roleName from by
      simpa only [WrittenChildCoordinates,selection,true_and] using childW.2)
    have sameCl := Option.some.inj (hasCl'.symm.trans hasCl)
    subst cl'
    obtain ⟨ls,leaf',leafAuth,leafBody⟩ := exact_body_points_to_original_bytes sc bodyCl
    have sameLeaf := (lookup_impl_agrees leafAuth leafLoc).1
    subst leaf'
    have clBytes := root.2.2.2.1.2.2.2 cl hasCl
    rw [selected]
    exact ⟨cl,ls,leaf,rfl,rfl,hasCl,clBytes.1,clBytes.2.1,clBytes.2.2,leafRole,leafBody⟩

theorem original_file_acceptance_implies_authored_byte_receipt
    {f : File} {q : Nat} {r : SelectedReport} {w : SurfaceWire}
    (ok : checkOriginalFile588 f q (.source r) (.source w) = true) : ByteReceipt f q r :=
  written_reference_exposes_exact_byte_receipt
    ((original_file_gate_iff_written_file_reference f q r w).mp ok)

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
