import Goal.ClosedBounds
import Goal.ArrowDemandCounterexample

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DomainChecksC709

def target : MonoTy := .arrow (.inter .int .bool) .bool
def lawful : MonoTy := .arrow .int .bool
def notLawful : MonoTy := .arrow .unit .bool

theorem old_conservative_check_was_inconclusive :
    SubtypeWitness.checkAt 50 lawful target = false ∧ RecordDecision.rigid (.inter .int .bool) = none :=
  ⟨rfl,rfl⟩

theorem arrow_with_head_intersection :
    Subtype lawful target ∧ SubtypeWitness.check lawful target = true :=
  ⟨SubtypeWitness.check_sound _ _ rfl,rfl⟩

theorem empty_cast_false_positive_stays_rejected :
    SubtypeWitness.check notLawful target = false ∧ ¬ Subtype notLawful target := by
  refine ⟨rfl,?_⟩
  intro out
  have back := (SubtypeWitness.check_exact_on_fragment notLawful target rfl).mpr out
  cases back

def selected : Scheme := ⟨0,[.subtype (.arrow .int .bool) (.arrow (.inter .int .bool) .bool)],.unit⟩

theorem singleton_ground_assignment_is_found :
    LexicalWitness.hasWitness selected = true ∧ selected.Instance .unit :=
  ⟨rfl,LexicalWitness.checked_instance selected (fun _ i => Fin.elim0 i) (fun i => i.elim0) rfl⟩

#guard RecordDecision.check (.arrow (.nominal 7) .unit)
  (.arrow (.inter .bool (.inter (.nominal 7) .any)) .unit) == some true
#guard RecordDecision.check (.arrow (.nominal 8) .unit)
  (.arrow (.inter .bool (.nominal 7)) .unit) == some false
#guard RecordDecision.check (.arrow (.arrow .never .never) .unit)
  (.arrow (.inter .bool (.nominal 7)) .unit) == some false
#guard RecordDecision.check
  (.record (.cons 7 (.arrow .int .bool) .nil))
  (.record (.cons 7 (.arrow (.inter .int .bool) .bool) .nil)) == some true

def selfDemand : Demand := .inter .int (.arrow .int .bool)

theorem mixed_shape_self_domain_is_checked :
    RecordDecision.check (.arrow .unit .bool) (.arrow selfDemand .bool) = some true ∧
      Subtype (.arrow .unit .bool) (.arrow selfDemand .bool) := by
  exact ⟨rfl,RecordDecision.check_sound _ _ rfl⟩

theorem mixed_shape_has_observational_bottom_arguments (c : CastTable) (k : Nat)
    (producer : MonoTy) (accepts : Accepts c producer selfDemand) (q : Probe) :
    q.holdsAt c k producer :=
  DisjointDomain.universal_from_disjoint selfDemand rfl c k producer (accepts k) q

#guard RecordDecision.check (.arrow .unit .int)
  (.arrow (.inter (.record .nil) (.arrow .int .bool)) .int) == some true
#guard RecordDecision.check (.arrow .unit .int)
  (.arrow (.inter (.record .nil) (.arrow .int .bool)) .bool) == some false
#guard RecordDecision.check (.arrow .unit .bool)
  (.arrow (.inter .int .bool) .bool) == some false

end Yulang.Goal.DomainChecksC709
