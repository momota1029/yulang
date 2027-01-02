import Std

/-!
# Collecting the suffix of a future-use preview

A step consumes a statement in the original environment and position.
The state includes the unsolved graph, lexical ports, pending selections
and scheduler. External inputs are fixed for the whole search. The
observation can reject any prefix, including one followed by a success.
-/
namespace Yuami.FuturePreview

variable {S I R : Type} (step : S → I → S) (initial : S) (solve : S → R)

/-- The checkpoint must equal the state *before* the earlier solve.
No condition on the result of that solve is used here. -/
theorem resume (prior suffix : List I) (saved : S)
    (same : saved = prior.foldl step initial) :
    solve (suffix.foldl step saved) =
      solve ((prior ++ suffix).foldl step initial) := by
  rw [List.foldl_append, same]

/-- Every tested extension gets the same observation. This also covers
decreasing lengths and an arbitrary order of successful and failed trials. -/
theorem trials (prior : List I) (suffixes : List (List I)) (saved : S)
    (same : saved = prior.foldl step initial) :
    suffixes.map (fun xs => solve (xs.foldl step saved)) =
      suffixes.map (fun xs => solve ((prior ++ xs).foldl step initial)) := by
  simp only [same, List.foldl_append]

#print axioms resume
#print axioms trials
end Yuami.FuturePreview
