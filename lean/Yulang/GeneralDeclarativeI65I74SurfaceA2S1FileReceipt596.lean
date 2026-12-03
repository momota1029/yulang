import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileSound596
import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FileRustParts596

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span)

/-- Optional evidence check for an external parser observation. The list
can constrain acceptance, but is not the decoder's input syntax tree;
the decoded file can only be the file read from the original bytes. -/
def decodeAndCheckCst (bs : ByteArray) (rows : List (Mark × Span)) : Option File := do
  let f ← decodeOriginalAssociatedFile bs
  if checkS1Original f rows then some f else none

theorem decode_check_cst_iff_canonical_and_exact_tape (bs : ByteArray)
    (rs : List (Mark × Span)) (f : File) :
    decodeAndCheckCst bs rs = some f ↔
      decodeOriginalAssociatedFile bs = some f ∧ rs = expectedRawOrder f := by
  unfold decodeAndCheckCst
  cases h : decodeOriginalAssociatedFile bs with
  | none => simp
  | some r =>
    change (if checkS1Original r rs then some r else none) = some f ↔
      some r = some f ∧ rs = expectedRawOrder f
    constructor
    · intro hit
      split at hit
      · rename_i good
        cases Option.some.inj hit
        exact ⟨rfl,(s1_original_file_gate_iff.mp good).2⟩
      · contradiction
    · rintro ⟨eq,tape⟩
      cases Option.some.inj eq
      exact ite_eq_left (s1_original_file_gate_iff.mpr ⟨(decoded_original_has_exact_text h).2,tape⟩)

def rustPartsFor (name : String) : List (Mark × Span) :=
  (rustParts.filter (·.1 == name)).map Prod.snd

set_option maxRecDepth 5000 in
theorem rust_table_counts_every_checked_child : rustParts.length = 162 := by decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.File596
