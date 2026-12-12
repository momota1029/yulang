import Fresh.ScalarBound

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Joint

/-- Specialize using the single-candidate path when the signature of
    each occurrence is forced. Keep the original search for ambiguity. -/
def compileSelected (e : Rec.Module) := e.block.selectResult.bind (generate e)

def checkSelected (e : Rec.Module) (cs : List Catcher) (mask : Effect.Permission) :=
  if permits cs && conforms e.body.ops cs mask then compileSelected e else none

theorem compileSelected_eq (e : Rec.Module) : compileSelected e = compile e := by
  rw [compileSelected,Link.Block.selectResult_eq,compile]

theorem checkSelected_eq (e : Rec.Module) (cs mask) :
    checkSelected e cs mask = compileChecked e cs mask := by
  rw [checkSelected,compileSelected_eq,compileChecked]

theorem selected_correct {e : Rec.Module} {cs mask p r} (out : checkSelected e cs mask = some p)
    (mem : r ∈ e.check cs mask) (depth) : p.runDense depth = e.run r depth := by
  rw [checkSelected_eq] at out
  exact runDense_checked out mem depth

end Fresh.Mono
