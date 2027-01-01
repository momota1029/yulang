import Std

/-!
# A default cut need not own a second copy of a decision graph

The cut reads only an observation of its origin. It may finish a combined
solve, request the pristine decision for its continuation, or fail (in
which case the origin determines diagnostic priority). A retry after a
failed combined solve also needs the pristine decision.
-/
namespace Yulang.UnifiedInference.DecisionOrigin

variable {Source Graph View Answer : Type}

inductive Use (G R : Type) where
  | finish (result : R)
  | resume (next : G → R)

def Use.run (u : Use Graph Answer) (restore : Unit → Graph) : Answer :=
  match u with
  | .finish a => a
  | .resume k => k (restore ())

theorem Use.finish_eq (a : Answer) (restore : Unit → Graph) :
    (Use.finish a).run restore = a := rfl

/-- 'valid' only concerns the actual observation at the cut. In particular,
    a parent's dropped operators must not be consulted there. -/
theorem defer (project : Source → Graph) (observe : Graph → View)
    (read : Source → View) (cut : Graph → View → Use Graph Answer)
    (original : Source) (prepared : Graph)
    (fresh : prepared = project original)
    (valid : read original = observe prepared) :
    (cut prepared (read original)).run (fun _ => project original) =
      (cut prepared (observe prepared)).run (fun _ => prepared) := by
  rw [valid, fresh]

/-- Savings for a series of nested checkpoints. A continuation needs
    one reconstruction. A committed result never needs one. -/
def restores : List (Use Graph Answer) → Nat
  | [] => 0
  | .finish _ :: us => restores us
  | .resume _ :: us => 1 + restores us

theorem accounting (us : List (Use Graph Answer)) :
    restores us + (us.filter (fun u => match u with
      | .finish _ => true
      | .resume _ => false)).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases u <;> simp only [restores, List.filter_cons, List.length_cons] <;> simp <;> omega

end Yulang.UnifiedInference.DecisionOrigin
