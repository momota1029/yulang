import Yulang.RegisterCalls

/-! Before the first eligible candidate only guards and activations
occur in this fragment. A pending owner is recorded once per guard.
A positive multiplicity matters, but its exact value is unobservable
here. Any release or capacity failure returns to the full search. -/
namespace VisibleGuards

inductive Event where
  | guard (owner : Nat)
  | activate (first count : Nat)

def inside (first count i : Nat) : Bool :=
  decide (first ≤ i ∧ i < first + count)

def exact : List Nat → Event → List Nat
  | xs, .guard i => i :: xs
  | xs, .activate a n => xs.filter (fun i => !(inside a n i))

def pending : List Nat → Event → List Nat
  | xs, .guard i => i :: xs
  | xs, .activate a n => xs.dropWhile (inside a n)

private theorem survives (p : Nat → Bool) (i : Nat) (xs : List Nat)
    (h : i ∈ xs) (off : p i = false) : i ∈ xs.dropWhile p := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · have ne : i ≠ x := by
        intro e
        rw [e, hx] at off
        contradiction
      have rest : i ∈ xs := by simpa [ne] using h
      simpa [hx] using ih rest
    · simpa [hx] using h

theorem covered (events : List Event) (xs ys : List Nat) (h : xs ⊆ ys) :
    events.foldl exact xs ⊆ events.foldl pending ys := by
  induction events generalizing xs ys with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | guard i =>
      intro x hx
      simp only [exact, pending, List.mem_cons] at *
      exact hx.imp_right (fun hm => h hm)
    | activate a n =>
      intro x hx
      simp only [exact, List.mem_filter, Bool.not_eq_true'] at hx
      exact survives _ _ _ (h hx.1) hx.2

theorem cleared (events : List Event) (h : events.foldl pending [] = []) :
    events.foldl exact [] = [] := by
  have sub := covered events [] [] (by simp)
  rw [h] at sub
  simpa using sub

#print axioms covered
#print axioms cleared
end VisibleGuards
