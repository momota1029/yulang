import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Theorem620
import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureCanonicalNeg620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118

theorem actual_swapped_bytes_keep_dictionary_members_with_swapped_physical_order :
    ((evaluate swappedBytes 11).map fun (r,_) => r.dict) =
      some (dictionary {s with left:=9,right:=8}) ∧
    ((evaluate swappedBytes 11).map fun (_,w) => w.writes.map ClaimedWrite.value) =
      some [3,2,2] := by
  simpa [evaluate,canonical_decoder_is_complete swappedBytes swapped swapped_canonical_written] using
    swapped_physical_evaluation_keeps_same_dictionary_members

theorem overlapping_impl_and_output_mismatch_decode_but_reject_any_claim
    (r : Report2) (w : Wire2) :
    decode overlapBytes = some multiple ∧ decode late_mismatchBytes = some late ∧
    checkOriginal overlapBytes 12 r w = false ∧ checkOriginal late_mismatchBytes 11 r w = false := by
  have ov := canonical_decoder_is_complete overlapBytes multiple overlap_canonical_written
  have lm := canonical_decoder_is_complete late_mismatchBytes late mismatch_canonical_written
  exact ⟨ov,lm,both_canonical_negatives_have_no_byte_only_claim_after_decode ov lm r w⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
