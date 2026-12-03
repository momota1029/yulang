import Yulang.GeneralDeclarativeI65I74SurfaceA2S1FrameCertificate597

/-! A physical tape must not swallow a real delimiter even when its proposed
raw slice concatenates to the exact bytes of the original source. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597

def mergedFixtureText : String := "enum seed = one\n\nenum rose = flower"
def mergedFixtureTape : List Frame := [⟨⟨0,mergedFixtureText.utf8ByteSize⟩,mergedFixtureText⟩]

theorem merged_reconstruction_is_literal_original :
    reconstructFramedBytes mergedFixtureTape = (mergedFixtureText ++ "\n").toByteArray := by
  unfold reconstructFramedBytes mergedFixtureTape
  change (String.ofList (mergedFixtureText.toList ++ ['\n'])).toByteArray = _
  rw [String.ofList_append,String.ofList_toList]

theorem merged_piece_hides_an_actual_delimiter :
    interiorPieceCheck mergedFixtureText.toList = false := by
  have head : Interior ("enum seed = one".toList) := by
    apply interior_no_lf
    intro c hit eq
    subst c
    exact (by decide : '\n' ∉ "enum seed = one".toList) hit
  have hit : takeFrame (mergedFixtureText.toList ++ Delimiter.eof.spelling) =
      some ("enum seed = one".toList,.more "enum rose = flower\n".toList) :=
    takeFrame_owned head (.more "enum rose = flower\n".toList)
  simp [interiorPieceCheck,hit]

theorem exact_bytes_and_offsets_do_not_authorize_joined_owners :
    reconstructFramedBytes mergedFixtureTape = (mergedFixtureText ++ "\n").toByteArray ∧
    mergedFixtureTape = placeFrames 0 (mergedFixtureTape.map Frame.raw) ∧
    checkByteCertificate (mergedFixtureText ++ "\n").toByteArray mergedFixtureTape = false := by
  refine ⟨merged_reconstruction_is_literal_original,rfl,?_⟩
  unfold checkByteCertificate
  change (decide (_ = _) && (interiorPieceCheck mergedFixtureText.toList && true) &&
    decide (reconstructFramedBytes mergedFixtureTape = (mergedFixtureText ++ "\n").toByteArray)) = false
  simp [merged_piece_hides_an_actual_delimiter]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S1.Frame597
