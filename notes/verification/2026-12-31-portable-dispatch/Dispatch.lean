import Std

/-! The arm-local comparison is observed only via the indicated join
    parameter. Absence models a failed computation on the selected edge. -/
namespace Yulang.Dispatch
variable {R : Type}

def branchJoin (p : Bool) (yes no : Unit → Option Bool)
    (join : Bool → Bool → R) : Option R :=
  if p then (yes ()).map (join p) else (no ()).map (join p)

theorem conjunction (p : Bool) (cmp : Unit → Option Bool) (k : Bool → Bool → R) :
    branchJoin p cmp (fun _ => some p) k =
      (if p then cmp () else some false).map (k p) := by
  cases p <;> rfl

theorem disjunction (p : Bool) (cmp : Unit → Option Bool) (k : Bool → Bool → R) :
    branchJoin p (fun _ => some p) cmp k =
      (if p then some true else cmp ()).map (k p) := by
  cases p <;> rfl

def encode (b : Bool) : Int := if b then 1 else 0

/-- Either successor can still use the predicate. The successor may
    return a terminal result instead of resuming the computation. -/
theorem compareBranch (test sense : Bool) (target fall : Int → R) :
    (let slot := encode test
     if decide (slot ≠ 0) == sense then target slot else fall slot) =
    (if test == sense then target (encode test) else fall (encode test)) := by
  cases test <;> cases sense <;> rfl

#print axioms conjunction
#print axioms disjunction
#print axioms compareBranch
end Yulang.Dispatch
