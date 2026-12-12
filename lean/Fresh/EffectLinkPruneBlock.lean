import Fresh.EffectLinkPrune

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Fresh.Interval
variable (e : Block)

/-- The final check runs once inside `attempt` and saves its witness.
    This also skips the final SCC solve if local constraints fail. -/
def pruned : List (Result e.size) :=
  match Scc.Online.infer e.group with
  | none => []
  | some x => (e.body.candidates x).filterMap (e.attempt x)

theorem attempt_filter (x : Scc.Output) (rs : List Route) :
    (rs.filter (available x)).filterMap (e.attempt x) = rs.filterMap (e.attempt x) := by
  rw [List.filterMap_filter]
  apply congrArg (fun f => rs.filterMap f)
  funext route
  split
  · rfl
  next bad =>
    cases h : e.attempt x route with
    | none => rfl
    | some r =>
      obtain ⟨_,_,_,w,_,_,eq,_⟩ := (e.attempt_exact ..).mp h
      exact False.elim (bad (Option.isSome_iff_exists.mpr ⟨w,eq⟩))

/-- Equality includes the order of reports and the selected witnesses. -/
theorem pruned_eq : e.pruned = e.infer := by
  rw [pruned,infer]
  cases run : Scc.Online.infer e.group with
  | none => rfl
  | some x =>
    have same := Uses.pruned_eq run e.body
    rw [Uses.pruned,keep_eq run] at same
    exact (e.attempt_filter x (e.body.candidates x)).symm.trans
      ((congrArg (List.filterMap (e.attempt x)) same).trans (e.attempt_filter x e.body.routes))

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
