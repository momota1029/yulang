import Goal.Lexical
import Goal.RecordOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.BottomCertificateC711

def upper {n : Nat} : Bound (Fin n) → Bool
  | .subtype (.param _) _ | .accepts (.param _) _ => true
  | _ => false

def allUpper (s : Scheme) : Bool := s.bounds.all upper

def assign (n : Nat) : Lexical.Assignment n := fun _ _ => .never

theorem upper_holds {n : Nat} (b : Bound (Fin n)) (ready : upper b = true) :
    Apply.Holds (assign n) b := by
  cases b with
  | subtype p q =>
    cases p <;> try contradiction
    exact Order.never_is_bottom _
  | accepts p q =>
    cases p <;> try contradiction
    exact Order.never_accepts_all_demands _ _

/-- Every constraint is an upper bound on a producer slot: assigning
bottom to all slots is an actual finite model, even with cyclic bounds.
This supplies only a witness, not a change to the returned scheme. -/
theorem has_instance (s : Scheme) (yes : allUpper s = true) :
    s.Instance (s.body.subst (assign s.parameters)) := by
  refine ⟨assign s.parameters,fun _ c k q _ => FunctionOrder.neverProbe c k q,?_,rfl⟩
  intro b inScheme
  have passed := List.all_eq_true.mp yes b inScheme
  have follows := upper_holds b passed
  cases b <;> exact follows

theorem witnessed (s : Scheme) (yes : allUpper s = true) : ∃ t, s.Instance t :=
  ⟨_,has_instance s yes⟩

abbrev cycle : Scheme := ⟨1,[.subtype (.param 0) (.record (.cons 0 (.param 0) .nil))],.param 0⟩
abbrev forcedCycle : Scheme := ⟨1,.subtype .unit (.param 0)::cycle.bounds,.param 0⟩

theorem cycle_has_finite_instance : cycle.Instance .never := has_instance cycle rfl

theorem forced_cycle_has_no_instance (t : MonoTy) : ¬ forcedCycle.Instance t := by
  rintro ⟨a,_,bounds,_⟩
  have source : Subtype (.unit : MonoTy) (a .producer 0) := bounds (.subtype .unit (.param 0)) (by simp [forcedCycle])
  have child : Subtype (a .producer 0) (.record (.cons 0 (a .producer 0) .nil)) :=
    bounds (.subtype (.param 0) (.record (.cons 0 (.param 0) .nil))) (by simp [forcedCycle,cycle])
  have width : Subtype (.record (.cons 0 (a .producer 0) .nil)) (.record .nil) := by
    apply RecordOrder.covariant
    intro label ty got
    simp [CastExtension.fieldAt] at got
  have no := Order.subtype_trans source (Order.subtype_trans child width)
    CastTable.empty (.record .nil) ((GroundCheck.accepts_iff _ _).mp rfl)
  exact no 0 .records True.intro

#guard allUpper cycle
#guard !allUpper forcedCycle

#print axioms has_instance
#print axioms forced_cycle_has_no_instance

end Yulang.Goal.BottomCertificateC711
