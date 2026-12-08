import Goal.DemandContainment
import Goal.GroundCheck
import Goal.PolarView
import Goal.RecordOrder

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SubtypeWitness


private theorem any_is_top (source : MonoTy) : Subtype source .any := by
  intro casts demand accepts k q seen
  have observed := accepts k q seen
  cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step]
  all_goals exact CastExtension.triv _ _ _

private theorem known_field {fields : RecordTy Empty .producer} {label : Nat}
    {visible target : MonoTy} (found : CastExtension.fieldAt fields label = some visible)
    (below : Subtype visible target) :
    Subtype (.record fields) (.record (.cons label target .nil)) := by
  apply RecordOrder.covariant
  intro l need available
  by_cases same : label=l
  · subst l
    simp [CastExtension.fieldAt] at available
    subst need
    exact ⟨visible,found,below⟩
  · simp [CastExtension.fieldAt,same] at available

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
    | .record fields,.record (.cons label need .nil) =>
      match CastExtension.fieldAt fields label with
      | some visible => checkAt fuel visible need
      | none => false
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
        · rename_i fields label need _
          cases selected : CastExtension.fieldAt fields label with
          | none => simp [selected] at accepted
          | some visible =>
            have yes : checkAt fuel visible need = true := by simpa [selected] using accepted
            exact known_field selected (ih visible need yes)
        · contradiction

def normalizedCheck (source target : MonoTy) : Bool :=
  match source,target with
  | .arrow _ _,.union _ _ => decide (source = ArrowUnion.prepare target)
  | _,_ => false

/-- The observation-preserving target view can expose a syntactic equality
without an additional recursive subtype search on the normalized types. -/
theorem normalized_check_sound (source target : MonoTy)
    (ok : normalizedCheck source target = true) : Subtype source target := by
  have same : source = ArrowUnion.prepare target := by
    cases source <;> cases target <;> simp [normalizedCheck] at ok
    exact ok
  intro casts demand fits
  rw [same]
  exact fun k q wanted => (ArrowUnion.observations target casts k q).mpr (fits k q wanted)

/-- Only use the higher-order test after the earlier decision really
returns `none`. For an exact negative result there is nothing to try. -/
def higherOrderCheck (source target : MonoTy) : Bool :=
  match source,target with
  | .arrow input output,.arrow requestedInput requestedOutput =>
    DemandContainment.preparedCheck input requestedInput &&
      (checkAt (GroundCheck.nodeCount output + GroundCheck.nodeCount requestedOutput)
        output requestedOutput || DemandContainment.check requestedOutput output)
  | _,_ => false

theorem higher_order_check_sound (source target : MonoTy)
    (yes : higherOrderCheck source target = true) : Subtype source target := by
  cases source <;> cases target <;> try contradiction
  rename_i input output requestedInput requestedOutput
  unfold higherOrderCheck at yes
  obtain ⟨domain,out⟩ := Bool.and_eq_true_iff.mp yes
  have outSound : Subtype output requestedOutput :=
    (Bool.or_eq_true_iff.mp out).elim (checkAt_sound _ _ _) (fun hit =>
      FunctionOrder.subtype_of_probes (DemandContainment.sound hit))
  have inc := DemandContainment.prepared_sound domain
  exact Order.subtype_trans (FunctionOrder.arrow_domain output (inc CastTable.empty))
    (FunctionOrder.arrow_result outSound requestedInput)

def check (source target : MonoTy) : Bool :=
  checkAt (GroundCheck.nodeCount source + GroundCheck.nodeCount target) source target ||
    match RecordDecision.check source target with
    | some verdict => verdict
    | none => normalizedCheck source target || higherOrderCheck source target

theorem check_sound (source target : MonoTy) (ok : check source target = true) :
    Subtype source target := by
  unfold check at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · exact checkAt_sound _ source target quick
  · cases got : RecordDecision.check source target with
    | some verdict =>
      have yes : verdict = true := by simpa [got] using rest
      exact RecordDecision.check_sound _ _ (by simpa [yes] using got)
    | none =>
      have alternate : normalizedCheck source target || higherOrderCheck source target = true := by
        simpa [got] using rest
      exact (Bool.or_eq_true_iff.mp alternate).elim
        (normalized_check_sound source target) (higher_order_check_sound source target)

theorem check_exact_on_fragment (source target : MonoTy)
    (supported : RecordDecision.supported target = true) :
    check source target = true ↔ Subtype source target := by
  refine ⟨check_sound source target,?_⟩
  intro holds
  have yes := (RecordDecision.check_exact source target supported).mpr holds
  simp [check,yes]

end Yulang.Goal.SubtypeWitness
