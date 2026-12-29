import Std

/-! The scrutinee consists solely of existing registers. A failed arm
    may have effects (e.g., its guard) but cannot mutate these bindings.
    Include the state after a miss in the next attempt. A hit has no
    obligation to evaluate later arms. -/
namespace CaseFields

variable {V S R : Type}

abbrev Arm (V S R : Type) := List V → S → Option R × S

def run (read : Unit → List V) : List (Arm V S R) → S → Option R × S
  | [], s => (none, s)
  | f :: fs, s =>
    match f (read ()) s with
    | (some x, t) => (some x, t)
    | (none, t) => run read fs t

theorem split (fields : List V) (box : List V → V) (unbox : V → List V)
    (h : unbox (box fields) = fields) (arms : List (Arm V S R)) (s : S) :
    run (fun _ => unbox (box fields)) arms s = run (fun _ => fields) arms s := by
  simp only [h]

theorem guarded_miss (fields : List V) (f : Arm V S R) (fs : List (Arm V S R))
    (s t : S) (miss : f fields s = (none, t)) :
    run (fun _ => fields) (f :: fs) s = run (fun _ => fields) fs t := by
  simp [run, miss]


#print axioms split
#print axioms guarded_miss
end CaseFields
