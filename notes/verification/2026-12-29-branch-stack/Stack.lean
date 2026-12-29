import Std

/- The explicit stack contains continuations, each recording the live
   prefix and where to put a child's answer. Only a completed pure
   computation may replace an ordinary call. -/
namespace IntegerStack

variable {A : Type}
abbrev Frame (A : Type) := A → A

def finish (v : A) (ks : List (Frame A)) := ks.foldl (fun a k => k a) v

inductive Run (cap : Nat) : A → List (Frame A) → A → Prop where
  | done (v : A) : Run cap v [] v
  | tail {v w r ks} (step : v = w) (next : Run cap w ks r) : Run cap v ks r
  | push {parent child r ks} (k : Frame A)
      (room : ks.length < cap) (split : parent = k child)
      (next : Run cap child (k :: ks) r) : Run cap parent ks r
  | pop {child r ks} (k : Frame A) (next : Run cap (k child) ks r) :
      Run cap child (k :: ks) r

theorem completed {cap : Nat} {v r : A} {ks : List (Frame A)}
    (h : Run cap v ks r) : finish v ks = r := by
  induction h with
  | done => rfl
  | tail step _ ih => rwa [step]
  | push k _ split _ ih => rw [split]; exact ih
  | pop _ _ ih => exact ih

theorem depth {remaining top i : Nat}
    (room : i < min remaining top) : i + 1 ≤ remaining ∧ i + 1 ≤ top := by omega

theorem spill {width index n header slot : Nat}
    (h : index < n) (t : slot < width) :
    header + index * width + slot < header + n * width := by
  have h₁ : (index + 1) * width ≤ n * width := Nat.mul_le_mul_right width h
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega

theorem fallback (ordinary : A) (attempt : Option A)
    (success : ∀ v, attempt = some v → Run cap ordinary [] v) :
    attempt.getD ordinary = ordinary := by
  cases eq : attempt with
  | none => rfl
  | some v => exact (completed (success v eq)).symm

#print axioms completed
#print axioms depth
#print axioms spill
#print axioms fallback
end IntegerStack
