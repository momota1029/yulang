import Goal.GroundCheck
import Goal.PolarView

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SubtypeWitness

deriving instance DecidableEq for Ty, RecordTy

private theorem any_is_top (source : MonoTy) : Subtype source .any := by
  intro casts demand accepts k q seen
  have observed := accepts k q seen
  cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  all_goals exact CastExtension.triv _ _ _

/-- Sound computable certificates for closed producer subsumption. Failure
is inconclusive; this is not a decision for the full all-cast order. -/
def checkAt : Nat → MonoTy → MonoTy → Bool
  | 0, source, target => decide (source = target)
  | fuel+1, source, target =>
    if source = target then true else
    match source,target with
    | .never,_ => true
    | _,.any => true
    | .union l r,_ => checkAt fuel l target && checkAt fuel r target
    | .arrow input output,.arrow requestedInput requestedOutput =>
      GroundCheck.accepts (PolarView.producerView requestedInput) input &&
        checkAt fuel output requestedOutput
    | _,_ => false

theorem checkAt_sound (fuel : Nat) (source target : MonoTy)
    (accepted : checkAt fuel source target = true) : Subtype source target := by
  induction fuel generalizing source target with
  | zero =>
    have eq : source = target := of_decide_eq_true accepted
    subst target
    exact Order.subtype_refl _
  | succ fuel ih =>
    by_cases equal : source = target
    · subst target
      exact Order.subtype_refl _
    · unfold checkAt at accepted
      split at accepted
      · contradiction
      · split at accepted
        · exact Order.never_is_bottom _
        · exact any_is_top _
        · simp only [Bool.and_eq_true] at accepted
          have both := accepted
          exact (Order.union_is_join _ _ _).mpr ⟨ih _ _ both.1,ih _ _ both.2⟩
        · rename_i input output requestedInput requestedOutput _
          simp only [Bool.and_eq_true] at accepted
          have both := accepted
          have passes := (GroundCheck.accepts_iff _ _).mp both.1
          have domain := FunctionOrder.arrow_domain output (fun k obs needed =>
            PolarView.producerView_guaranteed requestedInput CastTable.empty k obs
              (passes k obs needed))
          exact Order.subtype_trans domain
            (FunctionOrder.arrow_result (ih _ _ both.2) requestedInput)
        · contradiction

def check (source target : MonoTy) : Bool :=
  checkAt (GroundCheck.nodeCount source + GroundCheck.nodeCount target) source target

theorem check_sound (source target : MonoTy) (ok : check source target = true) :
    Subtype source target := checkAt_sound _ source target ok

end Yulang.Goal.SubtypeWitness
