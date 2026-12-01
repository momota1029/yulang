import Yulang.GeneralDeclarativeI65I74LocalStructuralExact507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessBound349 (Range)

def findFixedRangeOnTable507 (table : IndexedPathTable506) (c : Capture) : Option Range := do
  let lo ← queryOldPathTable507 table c.lower c.center
  let hi ← queryOldPathTable507 table c.center c.upper
  pure ⟨lo,hi⟩

theorem fixed_range_table_lookup_is_exact_implementation507
    (s : GeneralDeclarativeHead320.State) (c : Capture) :
    findFixedRangeOnTable507 (originalIndexedBoundTable506 s) c = findFixedOriginalRange507 s c := rfl

def findFixedTracksOnTable507 (table : IndexedPathTable506) (c : Nat → Capture) :
    List Nat → Option (List Range)
  | [] => some []
  | n::ns => do
    let w ← findFixedRangeOnTable507 table (c n)
    let ws ← findFixedTracksOnTable507 table c ns
    pure (w::ws)

theorem shared_table_finds_identical_ordered_tracks507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (ns : List Nat) :
    findFixedTracksOnTable507 (originalIndexedBoundTable506 s) c ns = findFixedOriginalTracks507 s c ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [findFixedTracksOnTable507,findFixedOriginalTracks507,fixed_range_table_lookup_is_exact_implementation507,ih]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
