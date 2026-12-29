import Window

namespace IntegerSubproblems.Window

-- The live range may be shorter than the allocated power-of-two buffer.
def Live (w far count : Nat) (t : Row) (i : Nat) (r : Row) : Prop :=
  ∀ k, i ≤ k → k < i+far → k < count → r (k%w) = t k

theorem lastUse (i far : Nat) :
    ∀ j d, j < i → d ≤ far → j+d < i+far := by
  intros
  omega

theorem take (w far near count i : Nat) (t r : Row)
    (order : 0 < near ∧ near < far) (fits : far ≤ w)
    (inside : i+far < count) (h : Live w far count t (i+1) r) :
    r ((i+far)%w) = t (i+far) ∧
    write w (i+far) 0 r ((i+near)%w) = t (i+near) ∧
    Live w far count t i (write w i (t i) (write w (i+far) 0 r)) := by
  have left : ∀ k, i < k → k < i+far →
      write w (i+far) 0 r (k%w) = t k := by
    intro k lo hi
    have distinct := (separate k (i+far) w hi (by omega)).symm
    rw [write, ite_eq_right distinct]
    exact h k (by omega) (by omega) (by omega)
  refine ⟨h _ (by omega) (by omega) inside, left _ (by omega) (by omega), ?_⟩
  intro k lo hi _
  by_cases e : k = i
  · subst k
    simp [write]
  · rw [write, ite_eq_right (separate i k w (by omega) (by omega))]
    exact left k (by omega) hi

#print axioms lastUse
#print axioms take
end IntegerSubproblems.Window
