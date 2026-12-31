import Yulang.DemandPlan

/-!
# Remove settled factors before observing an entire path

A binder may need the joint demands of several children. A terminal
with no demands succeeds in every environment. Before taking the cut,
eliminate unconditional success/failure and leave an undecided right
alternative suspended. This rewrite preserves answers under *all*
environments. It need not preserve individual traces or their order.
-/

namespace Yulang.Demand.Plan

variable {C : Type}

private def conjunction (p : Plan C) (q : Unit → Plan C) : Plan C :=
  match p with
  | .no => .no
  | .done [] => q ()
  | x =>
    match q () with
    | .no => .no
    | .done [] => x
    | y => .joint x y

private def disjunction (p : Plan C) (q : Unit → Plan C) : Plan C :=
  match p with
  | .no => q ()
  | .done [] => .done []
  | x => .fork fun b => if b then x else q ()

def factor : Plan C → Plan C
  | .joint p q => conjunction p.factor (fun _ => q.factor)
  | .fork f => disjunction (f true).factor (fun _ => (f false).factor)
  | .need f => .need fun c => (f c).factor
  | leaf => leaf

private theorem conjunction_iff (E : Env C) (p : Plan C) (q : Unit → Plan C) :
    Holds E (conjunction p q) ↔ Holds E p ∧ Holds E (q ()) := by
  unfold conjunction
  split
  · simp
  · simp [Covers]
  · split <;> simp_all [Covers]

private theorem disjunction_iff (E : Env C) (p : Plan C) (q : Unit → Plan C) :
    Holds E (disjunction p q) ↔ Holds E p ∨ Holds E (q ()) := by
  unfold disjunction
  split <;> simp [Covers]

theorem factor_exact (E : Env C) (p : Plan C) : Holds E p.factor ↔ Holds E p := by
  induction p <;> simp_all only [factor, conjunction_iff, disjunction_iff,
    joint_iff, fork_iff, need_iff]

end Yulang.Demand.Plan
