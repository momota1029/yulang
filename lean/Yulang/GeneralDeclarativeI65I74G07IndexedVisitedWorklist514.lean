import Yulang.GeneralDeclarativeI65I74G07IndexedShapeC415Packet514

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open FiniteWorklist (explore explore_cons)

def visitedOptionKey514 : Option Nat → Nat
  | none => 0
  | some x => x+1

theorem visited_keys_distinguish_the_artificial_start_from_every_real_name514 (x y : Option Nat) :
    visitedOptionKey514 x = visitedOptionKey514 y ↔ x = y := by
  cases x <;> cases y <;> simp [visitedOptionKey514]

abbrev VisitedNameTree514 := Std.TreeMap Nat Unit

def IndexedSeenExact514 (idx : VisitedNameTree514) (seen : List (Option Nat)) : Prop :=
  ∀ a, (idx[visitedOptionKey514 a]?).isSome = true ↔ a ∈ seen

theorem inserting_one_visited_name_is_exact_for_the_old_seen_list514
    (idx : VisitedNameTree514) (seen : List (Option Nat)) (valid : IndexedSeenExact514 idx seen)
    (current : Option Nat) :
    IndexedSeenExact514 (idx.insert (visitedOptionKey514 current) ()) (current::seen) := by
  intro q
  rw [Std.TreeMap.getElem?_insert,List.mem_cons]
  by_cases eq : q = current
  · subst current
    simp
  · have different : visitedOptionKey514 current ≠ visitedOptionKey514 q :=
      (fun key => eq ((visited_keys_distinguish_the_artificial_start_from_every_real_name514 _ _).mp key).symm)
    have compareDifferent : compare (visitedOptionKey514 current) (visitedOptionKey514 q) ≠ .eq := by
      simpa using different
    rw [ite_eq_right compareDifferent]
    simpa only [eq,false_or] using valid q

def indexedSeenScan514 (next : Option Nat → List (Option Nat))
    (resume : VisitedNameTree514 → List (Option Nat) → List (Option Nat) → List (Option Nat))
    (idx : VisitedNameTree514) (seen : List (Option Nat)) :
    List (Option Nat) → List (Option Nat)
  | [] => seen
  | current :: rest =>
      if (idx[visitedOptionKey514 current]?).isSome
        then indexedSeenScan514 next resume idx seen rest
        else resume (idx.insert (visitedOptionKey514 current) ()) (current::seen) (next current ++ rest)

def indexedSeenExplore514 (next : Option Nat → List (Option Nat)) :
    Nat → VisitedNameTree514 → List (Option Nat) → List (Option Nat) → List (Option Nat)
  | 0, _, seen, _ => seen
  | fuel+1, idx, seen, todo => indexedSeenScan514 next (indexedSeenExplore514 next fuel) idx seen todo

theorem indexed_visited_membership_preserves_the_full_ordered_worklist_result514
    (next : Option Nat → List (Option Nat)) (fuel : Nat)
    (idx : VisitedNameTree514) (seen todo : List (Option Nat)) (valid : IndexedSeenExact514 idx seen) :
    indexedSeenExplore514 next fuel idx seen todo = explore next fuel seen todo := by
  induction fuel generalizing idx seen todo with
  | zero => rfl
  | succ fuel ih =>
    induction todo generalizing idx seen with
    | nil => rfl
    | cons a tail inner =>
      rw [explore_cons]
      change (if (idx[visitedOptionKey514 a]?).isSome then indexedSeenExplore514 next (fuel+1) idx seen tail
        else indexedSeenExplore514 next fuel (idx.insert (visitedOptionKey514 a) ()) (a::seen) (next a ++ tail)) = _
      by_cases hit : a ∈ seen
      · have bit := (valid a).mpr hit
        rw [ite_eq_left bit,ite_eq_left hit]
        exact inner idx seen valid
      · have bit : ¬(idx[visitedOptionKey514 a]?).isSome = true := fun h => hit ((valid a).mp h)
        rw [ite_eq_right bit,ite_eq_right hit]
        exact ih _ _ _ (inserting_one_visited_name_is_exact_for_the_old_seen_list514 idx seen valid a)

def indexedSeenReach514 (next : Option Nat → List (Option Nat)) (fuel : Nat) : List (Option Nat) :=
  indexedSeenExplore514 next fuel {} [] [none]

theorem indexed_seen_reach_is_exactly_the_old_reach_from_the_same_artificial_start514
    (next : Option Nat → List (Option Nat)) (fuel : Nat) :
    indexedSeenReach514 next fuel = FiniteWorklist.reachable next fuel none := by
  unfold indexedSeenReach514 FiniteWorklist.reachable
  apply indexed_visited_membership_preserves_the_full_ordered_worklist_result514
  intro a
  simp

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
