import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Surface652

#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.declaration_written
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.callback_written
#print axioms Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.construction_written

namespace Yulang.Audit.I134C652Surface
set_option maxHeartbeats 1800000
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

theorem written_case_c652 :
    readDeclaration "struct relay 'e { run: () -> ['e] bool }" = some ("relay","e","run") ∧
    readCallback "my toss () = flip::coin()" = some ("toss",.operation "flip" "coin") ∧
    readCallback "my toss () = true" = some ("toss",.pure) ∧
    readConstruction "my packet = relay { run: toss }" =
      some ("packet","relay","run","toss") := by
  have d : declarationText "relay" "e" "run" = "struct relay 'e { run: () -> ['e] bool }" := by
    decide +kernel
  have c : callbackText "toss" (BodyRow.operation "flip" "coin").text = "my toss () = flip::coin()" := by
    decide +kernel
  have z : callbackText "toss" BodyRow.pure.text = "my toss () = true" := by
    decide +kernel
  have a : constructionText "packet" "relay" "run" "toss" = "my packet = relay { run: toss }" := by
    decide +kernel
  rw [← d,← c,← z,← a]
  exact ⟨declaration_written _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    callback_written "toss" (.operation "flip" "coin") (by decide +kernel) (by decide +kernel),
    callback_written "toss" .pure (by decide +kernel) trivial,
    construction_written _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩

end Yulang.Audit.I134C652Surface

#print axioms Yulang.Audit.I134C652Surface.written_case_c652
