import Yulang.StructuralBatchBudget
import Yulang.StructuralBatchTotal
import Yulang.StructuralFocusProbe
import Yulang.StructuralFocusExact

/-!
# Balancing eager decomposition against short-circuiting

At each budget, first look for a small pure comparison. If this
traversal runs out of fuel, try a focused comparison with the same
budget. Increase the budget only when both run out. Thus a cheap
failure can avoid opening the rest of a large shared tree. A record
or a nonempty row ends speculation as soon as it is encountered.
-/

namespace Yulang.StructuralDecisions.Batch

open SignedStructural Focus
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

inductive Route where
  | quick (result : Bool)
  | batch
  | direct
  deriving DecidableEq

def preview (a b : T) (n : Nat) : Limit :=
  match limit a n with
  | .fits r => limit b r
  | other => other

theorem preview_exhausted (a b : T) (n : Nat) (h : preview a b n = .exhausted) :
    n < nodes a + nodes b := by
  unfold preview at h
  split at h
  · rename_i r left
    have bound := (limit_fit a n r).mp left
    have := limit_exhausted b r h
    omega
  · have := limit_exhausted a n h
    omega

variable [DecidableEq K]

def trial (a b : T) (n : Nat) : Option Route :=
  match preview a b n with
  | .fits _ => some .batch
  | .unsupported => some .direct
  | .exhausted => (scan probe a b n).map fun pair => .quick pair.1

theorem trial_more (a b : T) (n : Nat) (h : trial a b n = none) :
    n < min (nodes a + nodes b) (scan counted a b).calls := by
  unfold trial at h
  split at h <;> try contradiction
  rename_i out
  have := preview_exhausted a b n out
  rw [probe_exact] at h
  split at h <;> first | contradiction | omega

def choose (a b : T) (n : Nat) : Route :=
  match _h : trial a b n with
  | some route => route
  | none => choose a b (2*n+1)
termination_by nodes a + nodes b - n
decreasing_by have := trial_more a b n _h; omega

theorem choose_hit (a b : T) (n : Nat) : ∃ k, trial a b k = some (choose a b n) := by
  rw [choose.eq_def]
  split
  · exact ⟨n, by assumption⟩
  · exact choose_hit a b (2*n+1)
termination_by nodes a + nodes b - n
decreasing_by
  have := trial_more a b n (by assumption)
  omega

def Route.run (a b : T) : Route → Bool
  | .quick result => result
  | .direct => scan plain a b
  | .batch =>
    match tryCheck a b with
    | some result => result
    | none => scan plain a b

theorem choose_exact (a b : T) (n : Nat) :
    (choose a b n).run a b = true ↔ Subtype a b := by
  obtain ⟨k, hit⟩ := choose_hit a b n
  unfold trial at hit
  generalize choose a b n = route at hit ⊢
  split at hit
  · cases hit
    rw [Route.run]
    split
    · apply tryCheck_exact; assumption
    · exact scan_plain a b
  · cases hit
    exact scan_plain a b
  · rw [probe_exact] at hit
    split at hit <;> try contradiction
    cases hit
    rw [Route.run, counted_exact]
    exact scan_plain a b

/-- Sum of all allowances, including both the first and final rounds.
Each allowance pays separately for the preview and the bounded scan. -/
def allowances (a b : T) (n : Nat) : Nat :=
  n + match _h : trial a b n with
  | some _ => 0
  | none => allowances a b (2*n+1)
termination_by nodes a + nodes b - n
decreasing_by have := trial_more a b n _h; omega

theorem allowances_le (a b : T) (n : Nat) :
    allowances a b n + n ≤
      max (2*n) (4 * min (nodes a + nodes b) (scan counted a b).calls) := by
  rw [allowances.eq_def]
  split
  · omega
  · rename_i out
    have := trial_more a b n out
    have ih := allowances_le a b (2*n+1)
    omega
termination_by nodes a + nodes b - n
decreasing_by
  have := trial_more a b n (by assumption)
  omega

end Yulang.StructuralDecisions.Batch
