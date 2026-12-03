import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located)
open S1.File596 S1.Frame597

def OrdinaryOrigin.owner : OrdinaryOrigin → Nat
  | .root q _ => q
  | .namedItem _ i _ | .recursiveRhs i _ => i

def WrittenOrdinaryOrigin (b : ByteArray) (f : File) (q : Nat) (c : Call)
    (o : OrdinaryOrigin) : Prop :=
  ∃ (s : Located Stmt), f.rows[o.owner]? = some s ∧
    b.extract s.span.startByte s.span.endByte = s.value.spell.toByteArray ∧
    match o with
    | .root j cs => j = q ∧ s.value = .call c ∧ cs = c.span s.span
    | .namedItem j _ loc =>
      ∃ n tag, j = q ∧ c.operand = .variant n tag ∧ s.value = .enum n tag ∧ loc = s.span
    | .recursiveRhs _ r =>
      ∃ written, s.value = .recursive written ∧ r = recOf s.span written

theorem every_ordinary_origin_from_original_entry_reads_its_authored_statement
    {b : ByteArray} {q : Nat} {p : Prefix} (lowered : lowerOriginal b q = some p) :
    ∃ (f : File) (c : Call), AuthoredFile b f ∧ CallAt f q c ∧
      ∀ o ∈ p.rows, WrittenOrdinaryOrigin b f q c o := by
  obtain ⟨p,s,c,lex,loc,hc,rfl⟩ := lowerOriginal_iff_exact_original_ingress.mp lowered
  have auth := (recoverLexicalTransfer_iff_original_reference.mp lex).1
  have atCall : CallAt p.file q c := by simp [CallAt,atStmt,loc,hc]
  refine ⟨p.file,c,auth,atCall,?_⟩
  intro o m
  change o ∈ OrdinaryOrigin.root q (c.span s.span) ::
    (p.file.rows.zipIdx.filterMap (writtenItem q c.operand) ++
      (p.file.rows.zipIdx.filterMap recursiveAt).map fun (i,r) => .recursiveRhs i r) at m
  simp only [List.mem_cons,List.mem_append,List.mem_filterMap,List.mem_map] at m
  rcases m with rfl | ⟨⟨a,i⟩,aMem,got⟩ | ⟨⟨i,r⟩,rMem,rfl⟩
  · exact ⟨s,loc,auth.2.2 q s loc,rfl,hc,rfl⟩
  · have aLoc := List.mem_zipIdx_iff_getElem?.mp aMem
    cases he : c.operand with
    | recCall n ar => simp [writtenItem,he] at got
    | variant n tag =>
      cases hv : a.value <;> simp [writtenItem,he,hv] at got
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := got
      exact ⟨a,aLoc,auth.2.2 i a aLoc,_,_,rfl,he,hv,rfl⟩
  · obtain ⟨⟨a,j⟩,aMem,got⟩ := rMem
    have aLoc := List.mem_zipIdx_iff_getElem?.mp aMem
    cases hv : a.value <;> simp [recursiveAt,hv] at got
    obtain ⟨rfl,rfl⟩ := got
    exact ⟨a,aLoc,auth.2.2 _ a aLoc,_,hv,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
