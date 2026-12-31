import Yulang.StructuralFocusCount

/-! # A bounded observation of the focused scan

Visits consume one unit on entry. A failed comparison returns its unspent
fuel immediately, distinguishing rejection from exhaustion. The bound
counts comparisons, excluding the work inside equality and fallback search.
-/

namespace Yulang.StructuralDecisions.Focus

open SignedStructural

variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

def probe : Ops (Nat → Option (Bool × Nat)) where
  leaf b n := some (b, n)
  search b n := some (b, n)
  both x y n :=
    match x n with
    | some (true, m) => y () m
    | other => other
  visit k := fun n =>
    match n with
    | 0 => none
    | n + 1 => k () n

private def Matches (p : Nat → Option (Bool × Nat)) (c : Count) : Prop :=
  ∀ n, p n = if c.calls ≤ n then some (c.answer, n - c.calls) else none

private theorem probe_leaf (b : Bool) : Matches (probe.leaf b) (counted.leaf b) := by
  intro n
  simp [probe, counted]

private theorem probe_search (b : Bool) : Matches (probe.search b) (counted.search b) := by
  intro n
  simp [probe, counted]

private theorem probe_visit {p c} (h : Matches p c) :
    Matches (probe.visit (fun _ => p)) (counted.visit (fun _ => c)) := by
  intro n
  cases n <;> simp [probe, counted, h _]

private theorem probe_both {p c} {q : Unit → Nat → Option (Bool × Nat)} {z : Unit → Count}
    (left : Matches p c) (right : Matches (q ()) (z ())) :
    Matches (probe.both p q) (counted.both c z) := by
  intro n
  cases h : c.answer
  · simp [probe, counted, left n, h]
  · by_cases le : c.calls ≤ n
    · have sub : (z ()).calls ≤ n - c.calls ↔ c.calls + (z ()).calls ≤ n := by omega
      simp [probe, counted, left n, h, le, right _, sub, Nat.sub_sub]
    · have short : ¬ c.calls + (z ()).calls ≤ n := by omega
      simp [probe, counted, left n, h, le, short]

private theorem probe_every {f : Nat → Nat → Option (Bool × Nat)} {g : Nat → Count}
    (h : ∀ i, Matches (f i) (g i)) (labels : List Nat) :
    Matches (every probe f labels) (every counted g labels) := by
  induction labels with
  | nil => exact probe_leaf _
  | cons i is ih => exact probe_both (h i) ih

variable [DecidableEq K]

private theorem scan_matches (n : Nat) (a b : T) (size : nodes a + nodes b ≤ n) :
    Matches (scan probe a b) (scan counted a b) := by
  induction n generalizing a b with
  | zero => cases a <;> simp [nodes] at size
  | succ n ih =>
    rw [scan.eq_def probe, scan.eq_def counted]
    apply probe_visit
    split
    · exact probe_leaf _
    split
    case h_8 =>
      split
      · rw [visible_empty, visible_empty]
        apply probe_every
        intro label
        split
        · rename_i x y _ _
          have left := x.property
          have right := y.property
          apply ih
          omega
        · exact probe_leaf _
      · split
        · exact probe_search _
        · exact probe_leaf _
    all_goals try exact probe_leaf _
    all_goals try split
    all_goals try exact probe_leaf _
    all_goals try apply probe_both
    all_goals try split
    all_goals try apply probe_both
    all_goals try exact probe_leaf _
    all_goals
      apply ih
      simp only [nodes] at size
      omega

theorem probe_exact (a b : T) (n : Nat) :
    scan probe a b n = if (scan counted a b).calls ≤ n then
      some ((scan counted a b).answer, n - (scan counted a b).calls) else none :=
  scan_matches _ _ _ (Nat.le_refl _) n

end Yulang.StructuralDecisions.Focus
