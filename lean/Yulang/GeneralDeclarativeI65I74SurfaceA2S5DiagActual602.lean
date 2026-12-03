import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Diagnostic602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Actual602

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
open SurfaceA2Goal594.Actual
open S5
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

theorem actual_root_diagnostics_distinguish_missing_overlap_and_role_rival :
    (authoredSeatView missingList seedCall).map diagnose = some .missing ∧
    (authoredSeatView spareAbsent602 seedCall).map diagnose = some (.unique mainSeat) ∧
    (authoredSeatView spareRigid602 seedCall).map diagnose = some (.unique mainSeat) ∧
    (authoredSeatView sameRole seedCall).map diagnose =
      some (.overlappingImpls mainSeat otherLabelSeat) ∧
    (authoredSeatView spareList602 seedCall).map diagnose =
      some (.competingRoles mainSeat spareSeat) := by decide

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
