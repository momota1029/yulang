import Fresh.EffectOpen

/-! A total matching arm subtracts the entire visible operation.
    It never compares type arguments. -/
namespace Fresh.Effect.Groups
variable {n : Nat}

def capture (x : Groups n) (z : Place n) (k : Key) : ArmInput :=
  ⟨k, ((x.slot k.parent).filter fun u =>
    decide (u.mark k.parent = origin z.zone k)).map Occurrence.args⟩

theorem capture_exact (x : Groups n) (z k args) :
    args ∈ (x.capture z k).instances ↔
      ∃ u ∈ x.slot k.parent, u.mark k.parent = origin z.zone k ∧ u.args = args := by
  simp [capture,and_assoc]

def subtract (x : Groups n) (z : Place n) (k : Key) (pat : Pattern) : Groups n where
  support := x.support
  unique := x.unique
  arms := x.capture z k :: x.arms
  slot p := (x.slot p).filter fun u =>
    decide (u.mark p ≠ origin z.zone k ∨ pat.covers = false)
  covered := fun p u h => x.covered p u (List.mem_filter.mp h).1

theorem subtract_exact (x : Groups n) (z k pat o) :
    (x.subtract z k pat).Has o ↔ residual x.Has (origin z.zone k) pat o := by
  simp only [residual,Has,subtract,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨m,h⟩,eq⟩
    rw [eq] at h
    exact ⟨⟨u,m,eq⟩,h⟩
  · rintro ⟨⟨u,m,eq⟩,h⟩
    exact ⟨u,⟨m,eq.symm ▸ h⟩,eq⟩

theorem handled_all (x : Groups n) (z : Place n) (k : Key) :
    ¬ (x.subtract z k .total).Has (origin z.zone k) := by
  simp [subtract_exact,residual,Pattern.covers]

end Fresh.Effect.Groups
