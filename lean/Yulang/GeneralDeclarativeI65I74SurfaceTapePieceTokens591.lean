import Yulang.GeneralDeclarativeI65I74SurfaceStageByteCoverage591

/-! Read canonical token bytes from the actual S1 child event, not just
from a report. The quoted text of a member does not attest its value. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
namespace Provenance591

open S1

def PrintedPiece : Statement → Piece → Option String
  | .role _ _ receiver method _, .roleSignature => some (MemberText receiver method)
  | .implementation _, .clause cl => some (clauseText cl)
  | .implementation _, .memberQuoted val => some (quoted val)
  | .recursive rec, .recursiveExpr => some (RecText rec)
  | .invocation c, .callExpr => some (CallText c)
  | .invocation _, .listItem o => some (operandText o)
  | _, _ => none

theorem exact_tape_child_has_the_printed_original_token {f : File} {q : Nat} {c : Call}
    {t : Tape} {child : Child} (sc : SyntaxScope f) (tape : ExactTape f q c t)
    (mem : child ∈ t.children) :
    ∃ row tok, f.statements[child.owner]? = some row ∧
      PrintedPiece row.value child.piece = some tok ∧
      BytesAt f child.raw.span tok ∧ child.raw.bytes = tok.toByteArray.data.toList := by
  obtain ⟨source,eqBytes⟩ := (tape.childrenExact child).mp mem
  obtain ⟨row,atRow,inside,tag⟩ := source
  have lift (tok) (text : BytesAt f child.raw.span tok) : child.raw.bytes = tok.toByteArray.data.toList :=
    eqBytes.trans (congrArg (fun b : ByteArray => b.data.toList) text)
  refine ⟨row,?_⟩
  have add (tok) (p : PrintedPiece row.value child.piece = some tok) (b : BytesAt f child.raw.span tok) :
      ∃ tok, f.statements[child.owner]? = some row ∧
        PrintedPiece row.value child.piece = some tok ∧ BytesAt f child.raw.span tok ∧
          child.raw.bytes = tok.toByteArray.data.toList :=
    ⟨tok,atRow,p,b,lift _ b⟩
  cases statement : row.value <;> cases piece : child.piece <;>
    simp only [statement,piece] at tag <;> try contradiction
  case role.roleSignature name binder receiver method member =>
    rw [← statement, ← piece]
    apply add (MemberText receiver method) (by simp only [statement,piece,PrintedPiece])
    rw [tag]
    exact (original_role_member_has_exact_source_tokens sc atRow statement).2.2
  case implementation.clause d cl =>
    rw [← statement, ← piece]
    apply add (clauseText cl) (by simp only [statement,piece,PrintedPiece])
    exact ((original_impl_has_exact_source_tokens sc atRow statement).2.2.2 _ tag).1
  case implementation.memberQuoted d val =>
    rw [← statement, ← piece]
    apply add (quoted val) (by simp only [statement,piece,PrintedPiece])
    have b := (original_impl_has_exact_source_tokens sc atRow statement).2.1
    rwa [tag] at b
  case recursive.recursiveExpr r =>
    rw [← statement, ← piece]
    apply add (RecText r) (by simp only [statement,piece,PrintedPiece])
    rw [tag]
    exact (original_recursive_record_has_exact_source_tokens sc atRow statement).2.2.1
  case invocation.callExpr c' =>
    rw [← statement, ← piece]
    apply add (CallText c') (by simp only [statement,piece,PrintedPiece])
    rw [tag]
    exact (original_call_has_exact_source_tokens sc atRow statement).2.1
  case invocation.listItem c' o =>
    rw [← statement, ← piece]
    apply add (operandText o) (by simp only [statement,piece,PrintedPiece])
    have b := (original_call_has_exact_source_tokens sc atRow statement).2.2.1
    rwa [tag] at b

theorem emitted_tape_child_has_exact_token_bytes {f : File} {q : Nat} {c : Call}
    {child : Child} (sc : SyntaxScope f) (ca : CallAt f q c)
    (mem : child ∈ (Emit574.emittedTape f q).children) :
    ∃ row tok, f.statements[child.owner]? = some row ∧
      PrintedPiece row.value child.piece = some tok ∧
      BytesAt f child.raw.span tok ∧ child.raw.bytes = tok.toByteArray.data.toList :=
  exact_tape_child_has_the_printed_original_token sc
    (Emit574.executable_tape_has_every_original_field sc ca) mem

end Provenance591
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
