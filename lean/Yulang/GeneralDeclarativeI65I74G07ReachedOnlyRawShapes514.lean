import Yulang.GeneralDeclarativeI65I74G07IndexedVisitedWorklist514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414 (rawShapeChildren496 rawStructuralPool496)
open OpenTail414.FiniteClosure496 (Graph)
open FiniteWorklist (Path)

def fastStrictCallback514 (pool : List Nat) (next : Nat → List Nat) (site : Nat) : List (Option Nat) :=
  indexedSeenReach514 (liftedOutgoing514 next site) (strictWorklistScope514 pool).length

theorem the_fast_strict_callback_returns_the_exact_original_ordered_list514
    (pool : List Nat) (next : Nat → List Nat) (site : Nat) :
    fastStrictCallback514 pool next site = strictSuccessorReach514 pool next site := by
  simp only [fastStrictCallback514,strictSuccessorReach514,indexed_seen_reach_is_exactly_the_old_reach_from_the_same_artificial_start514]

theorem all_returned_actual_callback_targets_stay_within_the_explicit_pool514
    (pool : List Nat) (next : Nat → List Nat) (within : ∀ a, next a ⊆ pool) (site b : Nat)
    (hit : some b ∈ strictSuccessorReach514 pool next site) : b ∈ pool := by
  let succ := liftedOutgoing514 next site
  let scope := strictWorklistScope514 pool
  have closed : FiniteWorklistRelative269.Closed succ scope := by
    intro u _ v nextHit
    change v ∈ (next (u.getD site)).map some at nextHit
    obtain ⟨q,edge,rfl⟩ := List.mem_map.mp nextHit
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_eraseDups.mpr (within _ edge),rfl⟩)
  have path : Path succ none (some b) :=
    (FiniteWorklistRelative269.reachable_exact succ scope closed none (some b) List.mem_cons_self).mp hit
  have member := FiniteWorklist.closed_path succ scope
    (fun u uIn _ nextHit => closed u uIn nextHit) path List.mem_cons_self
  change some b ∈ none :: pool.eraseDups.map some at member
  rcases List.mem_cons.mp member with empty|real
  · cases empty
  · obtain ⟨q,inside,eq⟩ := List.mem_map.mp real
    cases eq
    exact List.mem_eraseDups.mp inside

def reachedAnyLiteral514 (seen : List (Option Nat)) (ok : Nat → Bool) : Bool :=
  seen.any fun o =>
    match o with
    | none => false
    | some name => ok name

theorem scanning_only_visited_actual_names_is_exactly_the_original_reached_test514
    (pool : List Nat) (seen : List (Option Nat)) (ok : Nat → Bool)
    (within : ∀ n, some n ∈ seen → n ∈ pool) :
    reachedAnyLiteral514 seen ok = pool.any (fun n => seen.contains (some n) && ok n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [reachedAnyLiteral514,List.any_eq_true,List.contains_iff_mem,Bool.and_eq_true]
  constructor
  · rintro ⟨o,found,yes⟩
    cases o with
    | none => cases yes
    | some n => exact ⟨n,within n found,found,yes⟩
  · rintro ⟨n,_,found,yes⟩
    exact ⟨some n,found,yes⟩

def rawSiteWithFastVisited514 (s : Raw511) (labels : Nat → Nat) (adj : DirectedAdjacencyIndex514) (site : Nat) : Bool :=
  let pool := rawStructuralPool496 s site
  let keys := indexReachedTargets514 pool
  let next := fun x => if (keys[x]?).isSome then rootIndexedShapeChildren514 adj labels x else []
  reachedAnyLiteral514 (fastStrictCallback514 pool next site) (fun last => labels last == labels site)

theorem fast_membership_and_reached_only_scan_preserve_the_exact_raw_shape_decision514
    (s : Raw511) (labels : Nat → Nat) (site : Nat) :
    rawSiteWithFastVisited514 s labels (shapeOwnerAdjacency514 s labels) site =
      rawSiteWithIndexedShapes514 s labels (shapeOwnerAdjacency514 s labels) site := by
  let pool := rawStructuralPool496 s site
  let keys := indexReachedTargets514 pool
  let adj := shapeOwnerAdjacency514 s labels
  let next := fun x => if (keys[x]?).isSome then rootIndexedShapeChildren514 adj labels x else []
  have child : ∀ a, next a ⊆ pool := by
    intro a b got
    change b ∈ (if (keys[a]?).isSome then rootIndexedShapeChildren514 adj labels a else []) at got
    cases guard : (keys[a]?).isSome with
    | false => simp [guard] at got
    | true =>
      simp only [guard, ↓reduceIte,adj,the_owner_index_keeps_every_ordered_literal_child_list514,
        literalShapeSuccessors514,List.mem_flatMap] at got
      obtain ⟨row,written,found⟩ := got
      cases same : (labels a == labels row.left) with
      | false => simp [same] at found
      | true =>
        have accepted : b ∈ rawShapeChildren496 row := by simpa only [same, ↓reduceIte] using found
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨row,written,accepted⟩)
  change reachedAnyLiteral514 (fastStrictCallback514 pool next site) (fun last => labels last == labels site) =
    pool.any (fun last => (strictSuccessorReach514 pool next site).contains (some last) && labels last == labels site)
  rw [the_fast_strict_callback_returns_the_exact_original_ordered_list514]
  exact scanning_only_visited_actual_names_is_exactly_the_original_reached_test514 _ _ _
    (fun b hit => all_returned_actual_callback_targets_stay_within_the_explicit_pool514 _ _ child site b hit)

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
