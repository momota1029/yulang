import Yulang.GeneralDeclarativeI65I74SurfaceA2I134GroundDefer654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

/-- Intentionally omits role name, associated-output request and eventual
body from the actual K2-versus-first-argument election calculation.
It retains the original head and ordered lists of unnamed arguments.
This is not an alternative source parser. -/
def electionInputs654 (p : HeadRead × List WhereAt) : HeadRead × List (List Pat) :=
  (p.1,p.2.map (fun w => w.clause.args))

def onElectionInputs654 (x : Shape) (rows : List (HeadRead × List (List Pat))) : OriginalElection :=
  if rows.any (fun p => firstMatch x p.1 && p.2.any (fun ps => ps.any (fun
    | .var n => (capForWhere p.1 x).any (fun c => c.name == n && hasDirectCycle c.shape)
    | _ => false))) then .rejectedK2
  else plainElection x (rows.map Prod.fst)

theorem where_election_factors_through_inputs (x : Shape) (rows : List (HeadRead × List WhereAt)) :
    whereElection x rows = onElectionInputs654 x (rows.map electionInputs654) := by
  unfold whereElection onElectionInputs654
  rw [List.any_map,List.map_map]
  congr 1
  · congr 1
    apply congrArg (List.any rows)
    funext p
    dsimp [Function.comp,electionInputs654,seenWhereCycle]
    rw [List.any_map]
    rfl

/-- Even if the dictionary changes (including absent versus present),
the row chooser uses only its admitted input skeleton.
No readiness claim or scope admission is used as a filter. -/
theorem where_named_outputs_do_not_change_election (x y : Shape)
    (a b : List (HeadRead × List WhereAt))
    (receiver : x = y) (inputs : a.map electionInputs654 = b.map electionInputs654) :
    whereElection x a = whereElection y b := by
  rw [where_election_factors_through_inputs,where_election_factors_through_inputs,receiver,inputs]

theorem checked_original_elections_same_inputs {files other : List OriginalFile}
    {q r : OriginalOccurrence} {p s : ScopedTypedWhere654}
    (a : TypedElectionWritten files q p) (b : TypedElectionWritten other r s)
    (sameReceiver : p.inputs.receiver = s.inputs.receiver)
    (sameInputs : p.inputs.visible.map electionInputs654 = s.inputs.visible.map electionInputs654) :
    p.decision = s.decision := by
  rw [← (where_election_exact _ _ _).mpr a.2.2.2.2.2,
    ← (where_election_exact _ _ _).mpr b.2.2.2.2.2]
  exact where_named_outputs_do_not_change_election _ _ _ _ sameReceiver sameInputs

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
