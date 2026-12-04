import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureControls620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem positive_raw_bytes_decode_to_the_actual_file : decode positiveBytes = some f := by
  apply decode_of_scanned_canonical positive_canonical
  rfl

theorem true_two_sibling_original_is_accepted_and_byte_mutations_are_rejected :
    checkOriginal positiveBytes 11 report wire = true ∧
    checkOriginal positiveBytes 11 report forgedWire = false ∧
    checkOriginal positiveBytes 11 report droppedWire = false ∧
    checkOriginal positiveBytes 11 report reorderedWire = false ∧
    checkOriginal positiveBytes 11 report wrongSite = false ∧
    checkOriginal positiveBytes 11 report wrongDest = false ∧
    checkOriginal positiveBytes 11 report wrongState = false :=
  physical_mutations_are_rejected_after_the_actual_decode positive_raw_bytes_decode_to_the_actual_file

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
