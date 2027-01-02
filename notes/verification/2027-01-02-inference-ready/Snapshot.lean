import Std

/-!
Each cell is empty forever or has one writer and a fixed scheme. Attempts
are numbered in sequential order. Attempts in the same round read the
snapshot preceding all publications in that round. The set of observed
lookups, cell identities, writers and values are fixed. Other mutable
state, control flow, diagnostics and the correctness of Rust are outside
this model.
-/
namespace Yuami.Snapshot

variable {α : Type}

abbrev Table (α : Type) := Nat → Option (Nat × α)
abbrev Reads := Nat → Nat → Prop

def lookup (cells : Table α) (round : Nat → Nat) (cut cell : Nat) : Option α :=
  match cells cell with
  | none => none
  | some (writer, value) => if round writer < cut then some value else none

variable {cells : Table α} {reads : Reads} {round : Nat → Nat} {lo hi : Nat}

theorem lookup_iff {left right : Nat → Nat} {a b cell : Nat} :
    lookup cells left a cell = lookup cells right b cell ↔
    ∀ w x, cells cell = some (w, x) → (left w < a ↔ right w < b) := by
  unfold lookup
  cases cells cell with
  | none => exact ⟨fun _ _ _ h => (nomatch h), fun _ => rfl⟩
  | some p =>
    rcases p with ⟨w, x⟩
    change (if left w < a then some x else none) =
      (if right w < b then some x else none) ↔ _
    constructor
    · intro h w' x' writer
      cases writer
      constructor
      · intro hl
        by_cases hr : right w < b
        · exact hr
        · rw [ite_eq_left hl, ite_eq_right hr] at h
          contradiction
      · intro hr
        by_cases hl : left w < a
        · exact hl
        · rw [ite_eq_right hl, ite_eq_left hr] at h
          contradiction
    · intro h
      have same := h w x rfl
      by_cases hl : left w < a
      · rw [ite_eq_left hl, ite_eq_left (same.mp hl)]
      · rw [ite_eq_right hl, ite_eq_right (mt same.mpr hl)]

/-- A hit keeps the writer in a strictly earlier round. A miss with
a known writer keeps it in the same round or later. -/
theorem replay_iff :
    (∀ r c, reads r c → lookup cells id r c = lookup cells round (round r) c) ↔
    (∀ r c, reads r c → ∀ w x, cells c = some (w, x) → (w < r ↔ round w < round r)) :=
  ⟨fun h r c read => lookup_iff.mp (h r c read),
   fun h r c read => lookup_iff.mpr (h r c read)⟩

/-- A contiguous pack [lo, hi) can share its initial snapshot exactly
when no read in it depends on an earlier publication within the pack. -/
theorem pack_iff :
    (∀ r c, lo ≤ r → r < hi → reads r c → lookup cells id r c = lookup cells id lo c) ↔
    (∀ r c, lo ≤ r → r < hi → reads r c → ∀ w x, cells c = some (w, x) → w < r → w < lo) := by
  constructor
  · intro h r c l u read w x writer
    exact (lookup_iff.mp (h r c l u read) w x writer).mp
  · intro h r c l u read
    exact lookup_iff.mpr fun w x writer =>
      ⟨h r c l u read w x writer, fun before => Nat.lt_of_lt_of_le before l⟩

/-- Swapping a reader at 0 and the writer at 1 changes a miss into a hit. -/
theorem missed :
    let cells : Table Unit := fun _ => some (1, ())
    lookup cells id 0 0 = none ∧ lookup cells (fun i => 1 - i) 1 0 = some () :=
  ⟨rfl, rfl⟩

#print axioms lookup_iff
#print axioms replay_iff
#print axioms pack_iff
#print axioms missed
end Yuami.Snapshot
