import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileBodySeparation596

/-! The lexical candidate is not the final source entry point: lexical
natural values need not preserve the digit spelling, and lexically readable
declarations need not satisfy global binding. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594

theorem decimal_scanner_reads_padded_zero (tail : Input) :
    scanNatural ("000".toList ++ (']' :: tail)) = some (0,']'::tail) := by
  have digits : ∀ c ∈ "000".toList, c.isDigit = true := by
    intro c hc
    have same : c = '0' := by simpa using hc
    subst c
    decide
  have halt : stops Char.isDigit (']'::tail) := rfl
  have isNat := String.isNat_of_isDigit (s:="000") (by decide) digits
  have value : "000".toNat? = some 0 := by
    rw [String.toNat?_eq_some_ofDigitChars isNat]
    decide
  unfold scanNatural
  rw [take_run_append _ digits halt,drop_run_append _ digits halt,String.ofList_toList,value]
  rfl

def duplicateEnumStatements : List Stmt := [.enum "seed" "one",.enum "seed" "two"]
def duplicateEnumProposal : File := fileOf duplicateEnumStatements

theorem lexical_candidate_accepts_duplicate_declaration_syntax :
    scanCandidate duplicateEnumProposal.text = some duplicateEnumProposal.rows := by
  change scanCandidate (document duplicateEnumStatements) = some (makeRows 0 duplicateEnumStatements)
  apply scan_candidate_reads_document
  intro s mem
  simp only [duplicateEnumStatements,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with eq | eq <;> subst s <;> exact scan_enum_row (by decide) (by decide)

theorem raw_file_entry_rejects_a_lexically_readable_duplicate_enum :
    decodeOriginalAssociatedFile duplicateEnumProposal.text.toByteArray = none := by
  have gate : scopeCheck duplicateEnumProposal = false := by decide
  unfold decodeOriginalAssociatedFile decodeText
  rw [string_from_its_own_bytes]
  change (do
    let rs ← scanCandidate duplicateEnumProposal.text
    if scopeCheck ⟨duplicateEnumProposal.text,rs⟩
      then some (File.mk duplicateEnumProposal.text rs) else none) = _
  rw [lexical_candidate_accepts_duplicate_declaration_syntax]
  change (if scopeCheck duplicateEnumProposal then some duplicateEnumProposal else none) = _
  rw [gate]
  rfl

theorem successful_file_entry_requires_candidate_agreement_and_scope (s : String) (f : File) :
    decodeOriginalAssociatedFile s.toByteArray = some f ↔
      f.text = s ∧ scanCandidate s = some f.rows ∧ SyntaxScope f := by
  change ((String.fromUTF8? s.toByteArray).bind decodeText = some f) ↔ _
  rw [string_from_its_own_bytes]
  exact decodeText_iff s f

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
