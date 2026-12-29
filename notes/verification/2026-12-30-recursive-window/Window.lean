import IntegerSubproblems

/-! Storage refinement for IntegerSubproblems.line. At position i we
only retain values for the next width internal indices. -/
namespace IntegerSubproblems.Window

theorem separate (i k w : Nat) (lo : i < k) (hi : k < i+w) :
    k % w ≠ i % w := by
  have pos : 0 < w := by omega
  have h : k = i + (k-i) := by omega
  have small : k-i < w := by omega
  have li := Nat.mod_lt i pos
  conv => lhs; lhs; rw [h]
  rw [Nat.add_mod, Nat.mod_eq_of_lt small]
  by_cases e : i % w + (k-i) < w
  · rw [Nat.mod_eq_of_lt e]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

abbrev Row := Nat → Int

def Holds (w count : Nat) (t : Row) (i : Nat) (r : Row) : Prop :=
  ∀ k, i ≤ k → k < i+w → k < count → r (k%w) = t k

theorem empty (w count : Nat) (t r : Row) : Holds w count t count r := by
  intro k lo _ hi
  omega

def write (w i : Nat) (x : Int) (r : Row) : Row :=
  fun k => if k = i%w then x else r k

theorem slide {w count i : Nat} {t r : Row} (h : Holds w count t (i+1) r) :
    Holds w count t i (write w i (t i) r) := by
  intro k lo hi endp
  by_cases e : k = i
  · subst k
    simp [write]
  · rw [write, ite_eq_right (separate i k w (by omega) hi)]
    exact h k (by omega) (by omega) endp

-- A shift at least as long as the whole interval uses no storage.
def read (w count : Nat) (t r : Row) (k : Nat) : Int :=
  if k < count then r (k%w) else t k

theorem child {w count i : Nat} {t r : Row} (h : Holds w count t (i+1) r)
    (d : Nat) (pos : 0 < d) (fits : d ≤ w ∨ count ≤ d) :
    read w count t r (i+d) = t (i+d) := by
  unfold read
  split
  · exact h _ (by omega) (by omega) (by omega)
  · rfl

theorem completed (w count : Nat) (t : Row) (rows : Nat → Row)
    (step : ∀ i, i < count → rows i = write w i (t i) (rows (i+1))) :
    ∀ i, i ≤ count → Holds w count t i (rows i) := by
  have loop (n i : Nat) (eq : n+i = count) : Holds w count t i (rows i) := by
    induction n generalizing i with
    | zero =>
      have eq' : i = count := by omega
      subst i
      exact empty _ _ _ _
    | succ n ih =>
      rw [step i (by omega)]
      exact slide (ih (i+1) (by omega))
  exact fun i hi => loop (count-i) i (by omega)

#print axioms separate
#print axioms slide
#print axioms child
#print axioms completed
end IntegerSubproblems.Window
