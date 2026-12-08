import Goal.SubtypeWitness
import Goal.ArrowDemandCounterexample

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DecisionChecksC707

def wide : MonoTy :=
  .record (.cons 1 .int (.cons 9 .unit (.cons 2 .bool (.cons 1 .bool .nil))))

def small : MonoTy := .record (.cons 2 .bool (.cons 1 .int .nil))

def wrongVisible : MonoTy :=
  .record (.cons 1 .bool (.cons 2 .bool (.cons 1 .int .nil)))

def sourceArrow : MonoTy := .arrow .bool wide
def targetArrow : MonoTy := .arrow .bool small

theorem old_width_check_misses :
    SubtypeWitness.checkAt (GroundCheck.nodeCount wide + GroundCheck.nodeCount small) wide small = false :=
  rfl

theorem width_succeeds : RecordDecision.check wide small = some true := rfl
theorem width_is_exact : Subtype wide small := RecordDecision.check_sound _ _ width_succeeds

theorem wrong_visible_fails : ¬ Subtype wrongVisible small := by
  intro h
  have expected := (RecordDecision.check_exact wrongVisible small rfl).mpr h
  change some false = some true at expected
  cases expected

theorem rigid_arrow_succeeds : RecordDecision.check sourceArrow targetArrow = some true := rfl

theorem rigid_arrow_is_exact : Subtype sourceArrow targetArrow :=
  RecordDecision.check_sound _ _ rigid_arrow_succeeds

theorem formerly_unsupported_domain_is_rejected :
    RecordDecision.check (.arrow .unit .unit) (.arrow ArrowDemandCounterexample.strong .unit) = some false :=
  rfl

theorem all_cast_domain_is_necessary :
    ¬ ArrowOrderExact.DomainOrder .unit ArrowDemandCounterexample.strong := by
  intro weaker
  exact ArrowDemandCounterexample.empty_argument_order_not_enough
    ((ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨weaker,Order.subtype_refl _⟩)

#guard SubtypeWitness.check wide small
#guard !SubtypeWitness.check wrongVisible small
#guard SubtypeWitness.check sourceArrow targetArrow

def narrowerDemand : Demand := .record (.cons 7 .bool .nil)
def widerDemand : Demand := .record (.cons 7 .bool (.cons 9 .unit .nil))

theorem record_domain_contravariance_is_decided :
    RecordDecision.check (.arrow narrowerDemand wide) (.arrow widerDemand small) = some true :=
  rfl

theorem record_domain_wrong_direction_is_rejected :
    RecordDecision.check (.arrow widerDemand wide) (.arrow narrowerDemand small) = some false :=
  rfl

#guard SubtypeWitness.check (.arrow narrowerDemand wide) (.arrow widerDemand small)
#guard !SubtypeWitness.check (.arrow widerDemand wide) (.arrow narrowerDemand small)


theorem union_of_bottoms_is_bottom :
    RecordDecision.check (.union .never .never) .never = some true := rfl

theorem ordinary_int_is_not_bottom :
    ¬ Subtype (.union .never .int) .never := by
  intro typed
  have pass := (RecordDecision.check_exact _ _ rfl).mpr typed
  change some false = some true at pass
  cases pass

#guard SubtypeWitness.check (.union .never .never) .never
#guard !SubtypeWitness.check (.union .never .int) .never

end Yulang.Goal.DecisionChecksC707

