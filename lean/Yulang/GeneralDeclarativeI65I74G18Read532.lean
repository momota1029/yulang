import Yulang.GeneralDeclarativeI65I74G18TypedPort532
import Yulang.GeneralDeclarativeI65I74G18Wire532
import Yulang.GeneralDeclarativeI65I74G17OriginalReceipts531
import Yulang.GeneralDeclarativeI65I72CompletedInput404

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open ExactUnfinished531 (inputSite531)
open OriginalHandoff530 (rowWrite530)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open CommonNominalFullCarrier (Ty Equivalent)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeI65 (sourceRead401 evaluateMixedRhs401
  named_mixed_output_is_fixed_equation401)

def OriginalCompletedOutput532.need {R : SourcePrimitives} {s : State}
    {root : OriginalCompleted532 R s} (out : OriginalCompletedOutput532 root) : OutputNeed s :=
  ⟨out.producer,out.dictionary,out.output,out.row.output.receipt⟩

/-- Match the actual receiver by its written input ordinal and endpoints;
the lower has a declared nominal head in the actual output term. This
does not ask the fitting model for the native syntax of the lower. -/
structure OriginalPort532 {R : SourcePrimitives} (pre : FullState) (consumer : Request)
    {root : OriginalCompleted532 R pre.base} (out : OriginalCompletedOutput532 root) where
  input : Fin consumer.demand.arguments.length
  receiverCapture : Capture
  centerLower : receiverCapture.lower = consumer.demand.arguments[input].lower
  centerUpper : receiverCapture.upper = consumer.demand.arguments[input].upper
  otherCompletedDemand : root.need.producer.occurrence ≠ consumer.occurrence
  otherEmitter : out.producer.occurrence ≠ consumer.occurrence
  nominal : LiteralInputNeed404 pre.base receiverCapture out.need
  pin : PositionalRetention532 pre out

noncomputable def OriginalPort532.record {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (revision : Nat) : ReleaseRecord532 :=
  ⟨⟨revision,(completedPost532 pre root).retained.map rowWrite530⟩,
   ⟨⟨inputSite531 q a.input,a.receiverCapture.upper,root.need.producer.occurrence,
     root.need.producer.demand.role,out.path,a.pin.position⟩,out.wire⟩⟩

/-- The supplied current permissions are exact for this physical port
in this original successor. Their independent meaning is deliberately
not derived from completion, model fit, or witness bytes. -/
structure ExactPortCatalogue532 {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (current : Nat) (authorized : Prop) where
  entries : List ReleaseRecord532
  exactCurrent : a.record current ∈ entries ↔ authorized

noncomputable def readOriginalPort532 {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (current : Nat)
    (allowed : List ReleaseRecord532) (offered : ReleaseRecord532) : ReleaseResult532 :=
  readReleased532 (checkRawDemandCycle496 pre.base.core.current.ordinary q.demand)
    (some (a.record current)) allowed offered

theorem original_port_reopening_reflects_current_supplied_authority532
    {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (rev : Nat) {authorized : Prop}
    (ports : ExactPortCatalogue532 a rev authorized) (offer : ReleaseRecord532) :
    readOriginalPort532 a rev ports.entries offer = .reopened ↔
      ¬ RootCycle pre.base q ∧ offer = a.record rev ∧ authorized := by
  unfold readOriginalPort532
  rw [read_released_exactly_with_original_receipt_and_current_grant532]
  have raw : checkRawDemandCycle496 pre.base.core.current.ordinary q.demand = false ↔
      ¬ RootCycle pre.base q := by
    have positive : checkRawDemandCycle496 pre.base.core.current.ordinary q.demand = true ↔
        RootCycle pre.base q := check_raw_demand_cycle_exact496 ..
    rw [←positive]
    cases checkRawDemandCycle496 pre.base.core.current.ordinary q.demand <;> simp
  rw [raw]
  constructor
  · rintro ⟨safe,eq,hit⟩
    cases eq
    exact ⟨safe,rfl,ports.exactCurrent.mp hit⟩
  · rintro ⟨safe,rfl,active⟩
    exact ⟨safe,rfl,ports.exactCurrent.mpr active⟩

theorem original_port_K2_uses_the_ordinary_raw_state_even_with_release532
    {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (rev : Nat) (ports : List ReleaseRecord532)
    (offer : ReleaseRecord532) :
    readOriginalPort532 a rev ports offer = .rawRootK2 ↔ RootCycle pre.base q := by
  unfold readOriginalPort532
  rw [raw_root_K2_is_neither_missing_grant_nor_reopened532]
  exact check_raw_demand_cycle_exact496 ..

theorem exact_released_B6_output_means_the_original_receiver_in_post_models532
    {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (a : OriginalPort532 pre q out) (m : Model) (fit : FitsFull (completedPost532 pre root) m) :
    let output := out.event.outputs out.output
    ∃ value : Ty,
      pre.base.b6.read out.producer out.event.frame.ordinal out.output output.body = some output.plan ∧
      evaluateMixedRhs401 (sourceRead401 m (out.event.frame.slots output.body)) output.plan = some value ∧
      output.receipt.actualEquation m = some (q.demand.arguments[a.input].lower,value) ∧
      Equivalent (m.assignment q.demand.arguments[a.input].lower).1 value := by
  have rowTarget : out.row.target = q.demand.arguments[a.input].lower :=
    a.nominal.usesOriginalLower.trans a.centerLower
  obtain ⟨v,actual,eqv⟩ := postwrite_position_gives_same_model_meaning_not_earlier_permission532
    pre a.pin m fit
  obtain ⟨w,receipted,eval⟩ := named_mixed_output_is_fixed_equation401
    (out.event.outputs out.output) m
  change (out.event.outputs out.output).receipt.actualEquation m = some (out.row.target,v) at actual
  have values := congrArg Prod.snd (Option.some.inj (receipted.symm.trans actual))
  change w = v at values
  subst w
  rw [rowTarget] at actual eqv
  exact ⟨v,(out.event.outputs out.output).originalTyped,eval,actual,eqv⟩

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
