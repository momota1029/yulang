import Yulang.GeneralDeclarativeI65I74SurfaceRawByteReceipts591

/-! The original where seed has byte evidence even before any candidate
is selected or rejected. A where clause and its referenced role member
are separate tokens at separate typed source addresses. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1 S1.S2 S1.S2.S3

def RolePrefix (name binder : String) : String := "role " ++ name ++ " '" ++ binder ++ ":\n    "
def MemberText (receiver method : String) : String := "our " ++ receiver ++ "." ++ method ++ ": () -> str"

theorem original_role_member_has_exact_source_tokens {f : File} {i : Nat}
    {row : Located Statement} {name binder receiver method : String} {member : Span}
    (sc : SyntaxScope f) (loc : f.statements[i]? = some row)
    (tag : row.value = .role name binder receiver method member) :
    BytesAt f row.span (RolePrefix name binder ++ MemberText receiver method) ∧
    Span.inside row.span member = true ∧ BytesAt f member (MemberText receiver method) := by
  obtain ⟨spell,_,nested⟩ := spelling_of_original_row sc loc
  unfold SourceSpelling at spell
  rw [tag] at spell nested
  simp only [Bool.and_eq_true_iff] at spell
  have whole : BytesAt f row.span (RolePrefix name binder ++ MemberText receiver method) :=
    (bytes_at_iff_text_at ..).mpr spell.1.2
  have tok : BytesAt f member (MemberText receiver method) :=
    child_bytes_of_spelling (post := "") (by rwa [String.append_empty]) spell.2 (inside_end_le nested)
  exact ⟨whole,nested,tok⟩

def WhereSeedBytes (f : File) (w : WhereSeed) : Prop :=
  ∃ (d : Impl) (cl : Located Clause) (implRow roleRow : Located Statement)
    (binder receiver method : String) (member : Span),
    f.statements[w.source]? = some implRow ∧ implRow.value = .implementation d ∧
    LookupImpl f w.registryOrdinal w.source d ∧ d.prereq = some cl ∧
    w.clauseSpan = cl.span ∧ d.head = .list cl.value.binder ∧ w.binderKey = key w.source ∧
    BytesAt f w.clauseSpan (clauseText cl.value) ∧ Span.inside implRow.span w.clauseSpan = true ∧
    w.clauseSpan.endByte ≤ d.rhs.span.startByte ∧
    f.statements[w.childRoleSource]? = some roleRow ∧
    roleRow.value = .role cl.value.roleName binder receiver method member ∧
    BytesAt f roleRow.span (RolePrefix cl.value.roleName binder ++ MemberText receiver method) ∧
    Span.inside roleRow.span member = true ∧ BytesAt f member (MemberText receiver method)

theorem written_where_seed_exposes_its_clause_and_role_bytes {f : File} {w : WhereSeed}
    (sc : SyntaxScope f) (written : OriginalWhereSeed f w) : WhereSeedBytes f w := by
  obtain ⟨d,cl,implAt,here,loc,⟨m,b,r,s,roleAt⟩,head,k⟩ := written
  obtain ⟨implRow,a,ai⟩ := Emit574.registry_entry_source implAt
  obtain ⟨roleRow,br,bt⟩ := Raw576.original_get_row roleAt
  have im := (original_impl_has_exact_source_tokens sc a ai).2.2.2 cl here
  have role := original_role_member_has_exact_source_tokens sc br bt
  refine ⟨d,cl,implRow,roleRow,b,r,m,s,a,ai,implAt,here,loc,head,k,?_,?_,?_,br,bt,role⟩
  · rw [loc]; exact im.1
  · rw [loc]; exact im.2.1
  · rw [loc]; exact im.2.2

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
