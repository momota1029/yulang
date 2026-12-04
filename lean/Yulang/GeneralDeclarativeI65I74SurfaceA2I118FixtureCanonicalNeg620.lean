import Yulang.GeneralDeclarativeI65I74SurfaceA2I118FixtureSource620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
open I118
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

theorem swapped_canonical_written : Canonical swappedBytes swapped := by
  refine ⟨?_,rfl,rfl⟩
  apply congrArg String.toByteArray
  rfl

theorem overlap_canonical_written : Canonical overlapBytes multiple := by
  refine ⟨?_,rfl,rfl⟩
  apply congrArg String.toByteArray
  rfl

theorem mismatch_canonical_written : Canonical late_mismatchBytes late := by
  refine ⟨?_,rfl,rfl⟩
  apply congrArg String.toByteArray
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118.Examples
