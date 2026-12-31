import Std

namespace Yulang.Dense
variable {S I A : Type}

/-- A stateless owner carries just the request count. A step may skip
    requests or make several. Its payload and reply stay in the step. -/
theorem eraseUnit (step : S → I → S × Nat) (s : S) (q : Nat) (xs : List I) :
    (xs.foldl (fun acc i =>
      let r := step acc.1 i
      (r.1, (), acc.2.2 + r.2)) (s, (), q)).1 =
    (xs.foldl (fun acc i =>
      let r := step acc.1 i
      (r.1, acc.2 + r.2)) (s, q)).1 ∧
    (xs.foldl (fun acc i =>
      let r := step acc.1 i
      (r.1, (), acc.2.2 + r.2)) (s, (), q)).2.2 =
    (xs.foldl (fun acc i =>
      let r := step acc.1 i
      (r.1, acc.2 + r.2)) (s, q)).2 := by
  induction xs generalizing s q with
  | nil => exact ⟨rfl, rfl⟩
  | cons i xs ih => exact ih (step s i).1 (q + (step s i).2)

/-- The write remains checked before any later computation (including
    a handler response) may use the saved version. -/
theorem saved (xs : List A) (i : Nat) (x : A)
    (later : List A → Option A → S) (ok : i < xs.length) :
    later (xs.set i x) (xs.set i x)[i]? = later (xs.set i x) (some x) := by
  rw [List.getElem?_set_self ok]

#print axioms eraseUnit
#print axioms saved
end Yulang.Dense
