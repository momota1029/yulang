import Rig

/-! Recover a Boolean row from its all-false and singleton inputs.
    The agreement test below covers *every* input, including combinations
    of positions that did not occur in the reconstruction probes. -/
namespace Recover

variable {I : Type}

def row (xs : List I) (bias : Bool) (w x : I → Bool) : Bool :=
  bias || Matrix.dot Matrix.boolean xs w x

theorem dot_any (xs : List I) (w x : I → Bool) :
    Matrix.dot Matrix.boolean xs w x = xs.any (fun i => w i && x i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change (w i && x i || Matrix.dot Matrix.boolean xs w x) = _
    rw [ih, List.any_cons]

variable [DecidableEq I]

def single (i j : I) : Bool := decide (j = i)

def candidate (xs : List I) (f : (I → Bool) → Bool) : (I → Bool) → Bool :=
  row xs (f (fun _ => false)) (fun i => f (single i))

theorem probe (xs : List I) (w : I → Bool) (i : I) (hi : i ∈ xs) :
    Matrix.dot Matrix.boolean xs w (single i) = w i := by
  rw [dot_any, Bool.eq_iff_iff]
  simp [single, hi]

theorem recover (xs : List I) (bias : Bool) (w x : I → Bool) :
    candidate xs (row xs bias w) x = row xs bias w x := by
  cases bias with
  | true => simp [candidate, row]
  | false =>
    have empty : Matrix.dot Matrix.boolean xs w (fun _ => false) = false := by
      simp [dot_any]
    simp only [candidate, row, empty, Bool.false_or]
    rw [dot_any, dot_any xs w x, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    apply exists_congr
    intro i
    exact and_congr_right fun hi => by rw [probe xs w i hi]

/-- A function admits a row on xs exactly when its reconstructed row
    agrees everywhere. The list may omit or repeat coordinates. -/
theorem exact_iff (xs : List I) (f : (I → Bool) → Bool) :
    (∀ x, candidate xs f x = f x) ↔ ∃ bias w, f = row xs bias w := by
  constructor
  · intro h
    exact ⟨f (fun _ => false), fun i => f (single i), (funext h).symm⟩
  · rintro ⟨b, w, rfl⟩ x
    exact recover xs b w x

#print axioms dot_any
#print axioms probe
#print axioms recover
#print axioms exact_iff

end Recover
