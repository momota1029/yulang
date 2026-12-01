import Yulang.GeneralDeclarativeI65I74G07VisitReification510

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

mutual
theorem successful_old_tree_replay_gives_the_independent_plan_with_code_bound510
    {p : FullProblem} (locate : LocateSourceEvent510 p) (read : ReadActualEvents509 p)
    (located : CompleteLocatedRows510 locate read) (q : I72.Request) (w : TreeCode509)
    (ok : (replayOriginalTree509 read q w).isSome = true)
    (fuel : Nat) (enough : (packVisitTree509 w).length ≤ fuel) :
    OriginalOrderedVisitPlan510 locate fuel q w := by
  cases w with
  | node i old =>
    cases fuel with
    | zero => simp [packVisitTree509] at enough
    | succ n =>
      have cap : (packVisitForest509 old).length ≤ n := by
        simp only [packVisitTree509,List.length_cons] at enough
        omega
      obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp ok
      unfold replayOriginalTree509 at ran
      obtain ⟨e,observed,trail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨prior,found,_⟩ := Option.bind_eq_some_iff.mp trail
      exact ⟨e,located _ _ _ observed,
        successful_old_forest_replay_gives_the_same_independent_plan510 locate read located e.1.kids old
          (Option.isSome_iff_exists.mpr ⟨prior,found⟩) n cap⟩

theorem successful_old_forest_replay_gives_the_same_independent_plan510
    {p : FullProblem} (locate : LocateSourceEvent510 p) (read : ReadActualEvents509 p)
    (located : CompleteLocatedRows510 locate read) (qs : List I72.Request) (w : ForestCode509)
    (ok : (replayOriginalForest509 read qs w).isSome = true)
    (fuel : Nat) (enough : (packVisitForest509 w).length ≤ fuel) :
    OriginalOrderedForestPlan510 (OriginalOrderedVisitPlan510 locate fuel) qs w := by
  cases w with
  | nil =>
    cases qs with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons t ts =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      have input := enough
      simp only [packVisitForest509,List.length_cons,List.length_append] at input
      have headBound : (packVisitTree509 t).length ≤ fuel := by omega
      have tailBound : (packVisitForest509 ts).length ≤ fuel := by omega
      obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp ok
      unfold replayOriginalForest509 at ran
      obtain ⟨a,readA,rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨b,readB,_⟩ := Option.bind_eq_some_iff.mp rest
      exact .cons
        (successful_old_tree_replay_gives_the_independent_plan_with_code_bound510 locate read located q t
          (Option.isSome_iff_exists.mpr ⟨a,readA⟩) fuel headBound)
        (successful_old_forest_replay_gives_the_same_independent_plan510 locate read located qs ts
          (Option.isSome_iff_exists.mpr ⟨b,readB⟩) fuel tailBound)
end

theorem automatic_plan_equals_the_old_successful_packet_in_an_address_unique_catalogue510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (unique : CatalogueRequestUnique510 rows)
    (q : I72.Request) (prior : TreeCode509)
    (ok : (replayOriginalTree509 (readEventsFromPinnedInputs510 rows) q prior).isSome = true) :
    planAtTableBound510 rows q = some prior := by
  let locate := locateUniquePinnedEvent510 rows
  let read := readEventsFromPinnedInputs510 rows
  have located := every_read_event_in_an_address_unique_pinned_catalogue_is_located510 rows unique
  have plan := successful_old_tree_replay_gives_the_independent_plan_with_code_bound510 locate read located
    q prior ok (packVisitTree509 prior).length (Nat.le_refl _)
  have closed := any_finite_successful_plan_requires_a_closed_source_catalogue510 locate q _ prior plan
  obtain ⟨built,found⟩ := Option.isSome_iff_exists.mp
    ((finite_table_planner_has_a_result_exactly_when_original_requests_are_closed510 rows q).mpr closed)
  have same := an_address_unique_planner_reifies_every_old_successful_visit_code510 rows unique q built prior found ok
  exact same ▸ found

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
