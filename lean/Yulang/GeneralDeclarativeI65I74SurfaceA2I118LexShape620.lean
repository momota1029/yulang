import Yulang.GeneralDeclarativeI65I74SurfaceA2I118Child620

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (word quoted)
open S1.File596
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000

/-- A lexical descriptor, not a claim that decoding or selection
succeeded. Bindings determine whether these words are legal. -/
def LexRow2 (r : Row) : Prop :=
  match r.base with
  | .enum n t => word n = true ∧ word t = true ∧ r.second = none
  | .role ro => LexRole ro ∧ r.second = none
  | .impl d => LexImpl d ∧ (∀ w, r.second = some w → LexWhere w)
  | .recursive rc => LexRec rc ∧ r.second = none
  | .call c => LexCall c ∧ r.second = none

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
