import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameMerge597

/-! The physical framer need not reject leading trivia within one raw
piece. The fixed canonical grammar does. Keep those signals distinct. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

open SurfaceA2Goal594
open SurfaceA1Goal570 (Located)

def canonicalInitial : Stmt → Char
  | .enum .. => 'e'
  | .role _ => 'r'
  | .impl _ => 'i'
  | .recursive _ | .call _ => 'm'

theorem canonical_spelling_begins_with_its_root_initial (s : Stmt) :
    s.spell.toList.head? = some (canonicalInitial s) := by
  cases s <;> simp [Stmt.spell,implLead,canonicalInitial,String.toList_append]

theorem checked_owner_starts_at_the_written_root_keyword {b : ByteArray} {tape : List Frame}
    {f : File} {i : Nat} {head : Frame}
    (cert : verifyOwnerFrames b tape = some f) (atOwner : tape[i]? = some head) :
    ∃ r : Located Stmt, f.rows[i]? = some r ∧
      head.raw.toList.head? = some (canonicalInitial r.value) := by
  obtain ⟨_,shape⟩ := verifyOwnerFrames_iff_original_owners.mp cert
  rw [shape] at atOwner
  cases atRow : f.rows[i]? with
  | none => simp [rowFrames,atRow] at atOwner
  | some r =>
    have eq : (⟨r.span,r.value.spell⟩ : Frame) = head := by simpa [rowFrames,atRow] using atOwner
    subst head
    exact ⟨r,rfl,canonical_spelling_begins_with_its_root_initial r.value⟩

theorem physical_owner_starting_at_lf_cannot_certify_canonical_file {b : ByteArray}
    {tape : List Frame} {i : Nat} {head : Frame}
    (read : tape[i]? = some head) (lf : head.raw.toList.head? = some '\n') :
    verifyOwnerFrames b tape = none := by
  cases got : verifyOwnerFrames b tape with
  | none => rfl
  | some f =>
    obtain ⟨row,_,shape⟩ := checked_owner_starts_at_the_written_root_keyword got read
    have eq : canonicalInitial row.value = '\n' := Option.some.inj (shape.symm.trans lf)
    have no : canonicalInitial row.value ≠ '\n' := by cases row.value <;> simp [canonicalInitial]
    exact False.elim (no eq)

def tripleBreakText : String := "enum seed = one\n\n\nenum rose = flower\n"
def afterTripleBreak : List Frame := placeFrames 0 ["enum seed = one","\nenum rose = flower"]

theorem triple_lf_can_frame_but_is_not_the_canonical_separator :
    frameOriginal tripleBreakText.toByteArray = some afterTripleBreak ∧
    checkByteCertificate tripleBreakText.toByteArray afterTripleBreak = true ∧
    verifyOwnerFrames tripleBreakText.toByteArray afterTripleBreak = none := by
  have e (word : Chars) (h : '\n' ∉ word) : Interior word :=
    interior_no_lf word (fun c mem eq => h (eq ▸ mem))
  have w₁ : Interior ("enum seed = one".toList) := e _ (by decide)
  have w₂ : Interior ("\nenum rose = flower".toList) :=
    Interior.line (by decide : 'e' ≠ '\n') (e ("num rose = flower".toList) (by decide))
  have read : frameOriginal tripleBreakText.toByteArray = some afterTripleBreak := by
    apply (frameOriginal_iff_written_framing _ _).mpr
    refine ⟨["enum seed = one".toList,"\nenum rose = flower".toList],?_,rfl,?_⟩
    · intro w mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with eq | eq <;> subst w
      · exact ⟨w₁,by decide⟩
      · exact ⟨w₂,by decide⟩
    · simp [afterTripleBreak]
  let next : Frame := ⟨⟨17,36⟩,"\nenum rose = flower"⟩
  have atSecond : afterTripleBreak[1]? = some next := by rfl
  exact ⟨read,(check_byte_certificate_exactly_matches_independent_producer _ _).mpr read,
    physical_owner_starting_at_lf_cannot_certify_canonical_file atSecond (by simp [next])⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
