import Std

/-!
Ordinals identify occurrences of positive reads, even if several read the
same slot. The mismatch bit at each ordinal uses the actual allocation at
the guard. This assumes stable bindings and immutable notifications. Missing
declarations, negative reads and pending notifications may use the fallback.
-/
namespace Yuami.Signal

def scan (bad : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | n + 1 => if bad i then i else scan bad (i+1) n

def mark (bad : Nat → Bool) (best i : Nat) :=
  if bad i then min i best else best

private theorem bounds {x a b : Nat} : x ≤ min a b ↔ x ≤ a ∧ x ≤ b := by
  rw [Nat.min_def]
  split
  · rename_i h
    exact ⟨fun e => ⟨e, Nat.le_trans e h⟩, And.left⟩
  · rename_i h
    exact ⟨fun e => ⟨Nat.le_trans e (Nat.le_of_not_ge h), e⟩, And.right⟩

private theorem commute (bad : Nat → Bool) (x y best : Nat) :
    mark bad (mark bad best x) y = mark bad (mark bad best y) x := by
  have swap (a b k : Nat) : min a (min b k) ≤ min b (min a k) := by
    have ⟨ha, rest⟩ := bounds.mp (Nat.le_refl (min a (min b k)))
    have ⟨hb, hk⟩ := bounds.mp rest
    exact bounds.mpr ⟨hb, bounds.mpr ⟨ha, hk⟩⟩
  unfold mark
  cases bad x <;> cases bad y
  · rfl
  · rfl
  · rfl
  · exact Nat.le_antisymm (swap y x best) (swap x y best)

theorem reorder (bad : Nat → Bool) {xs ys : List Nat} (p : xs.Perm ys) (best : Nat) :
    xs.foldl (mark bad) best = ys.foldl (mark bad) best := by
  induction p generalizing best with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y tail =>
    change tail.foldl _ (mark bad (mark bad best y) x) =
      tail.foldl _ (mark bad (mark bad best x) y)
    rw [commute bad y x best]
  | trans _ _ left right => exact (left best).trans (right best)

private theorem stable (bad : Nat → Bool) (k i n : Nat) (h : k < i) :
    (List.range' i n).foldl (mark bad) k = k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : mark bad k i = k := by
      rw [mark, Nat.min_def, ite_eq_right (Nat.not_le_of_gt h)]
      cases bad i <;> rfl
    rw [List.range'_succ, List.foldl_cons, e]
    exact ih (i+1) (Nat.le.step h)

private theorem ordered (bad : Nat → Bool) (i n : Nat) :
    (List.range' i n).foldl (mark bad) (i+n) = scan bad i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, scan, mark, Nat.min_eq_left (Nat.le_add_right i (n+1))]
    by_cases h : bad i = true
    · rw [ite_eq_left h, ite_eq_left h]
      exact stable bad i (i+1) n (Nat.lt_succ_self i)
    · rw [ite_eq_right h, ite_eq_right h, Nat.add_succ, ← Nat.succ_add]
      exact ih (i+1)

/-- The sentinel n means every read matched. A permutation supplies exactly
one notification per read, without requiring delivery in scan order. -/
theorem earliest (bad : Nat → Bool) (n : Nat) (events : List Nat)
    (cover : events.Perm (List.range' 0 n)) :
    events.foldl (mark bad) n = scan bad 0 n := by
  have h := ordered bad 0 n
  rw [Nat.zero_add] at h
  exact (reorder bad cover n).trans h

/-- Earlier guard failures have priority. Only a complete shortcut must
agree with the ordered path. The fallback need not handle reads uniformly. -/
theorem guarded {A : Type} (prior : Option A) (fallback : A) (result : Nat → A)
    (bad : Nat → Bool) (n : Nat) (events : List Nat) (ready : Bool)
    (cover : ready = true → events.Perm (List.range' 0 n))
    (normal : ready = true → fallback = result (scan bad 0 n)) :
    prior.getD (if ready then result (events.foldl (mark bad) n) else fallback) =
      prior.getD fallback := by
  by_cases h : ready = true
  · rw [ite_eq_left h, earliest bad n events (cover h), normal h]
  · rw [ite_eq_right h]

/-- A previous success survives expiration of weak references if the
owner identities and the tested links have not changed. -/
def Held (owner link live : Nat → Prop) :=
  ∀ i, link i → live i → owner i

theorem reuse {owner link before now : Nat → Prop}
    (success : Held owner link before) (noRevival : ∀ i, link i → now i → before i) :
    Held owner link now :=
  fun i edge live => success i edge (noRevival i edge live)

#print axioms reorder
#print axioms earliest
#print axioms guarded
#print axioms reuse
end Yuami.Signal
