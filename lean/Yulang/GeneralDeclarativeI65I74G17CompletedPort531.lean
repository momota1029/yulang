import Yulang.GeneralDeclarativeI65I74G17SourcePath531
import Yulang.GeneralDeclarativeI65I74CompletedLowerEntry438

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open CompletedEntry438 (Wire438 Replay438)

def priorPortAuthority531 {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) :
    PortAuthority531 s :=
  let c := a.selected.invocation.chosen
  fun site need =>
    site = outputSite531 c.need.producer c.need.ordinal ∧ need = c.need ∧
    Nonempty (LiteralInputNeed404 s c.gate.arg need)

def priorCompletedReceipt531 {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) :
    CompletedHeadReceipt531 PriorSource406 (liftState s) (priorPortAuthority531 a)
      (outputSite531 a.selected.invocation.chosen.need.producer a.selected.invocation.chosen.need.ordinal) := by
  let c := a.selected.invocation.chosen
  let actual := c.producer
  let need := c.gate.required
  have code : fixedValueCode403 (actual.event.outputs c.need.ordinal).rhs =
      some (.nominal need.key need.arguments) := by
    change fixedValueCode403 (actual.event.outputs c.need.ordinal).receipt.rhs = _
    rw [actual.sameTypedOutput]
    exact need.nominalCode
  have eqCode := Option.some.inj (a.selected.head.code.symm.trans code)
  have target : c.need.producer.demand.outputs[c.need.ordinal].target = c.gate.arg.lower :=
    a.selected.head.retained.target
  refine ⟨c.need,actual.event,actual.diagnostic,actual.source,actual.completion,actual.sameTypedOutput,
    ⟨rfl,rfl,⟨need⟩⟩,rfl,need.key,need.arguments,code,.inr ⟨a.selected.head.retained.rowOrdinal,?_⟩⟩
  change s.core.current.ordinary.equations[a.selected.head.retained.rowOrdinal]? =
    some ⟨c.need.producer.demand.outputs[c.need.ordinal].target,.nominal need.key need.arguments⟩
  rw [target,←eqCode]
  exact a.selected.head.retained.row

def priorPortInput531 {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) :
    Fin q.demand.arguments.length :=
  ⟨0,by simp [a.selected.invocation.chosen.gate.exactArg]⟩

def exactPriorPortTape531 {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) :
    SupportWire531 :=
  let c := a.selected.invocation.chosen
  ⟨[⟨inputSite531 q (priorPortInput531 a),.structural⟩,
    ⟨outputSite531 c.need.producer c.need.ordinal,.completed⟩],[(0,1)]⟩

theorem actual_public_completed_port_reopens_old_head_without_issuing_any_release531
    {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) :
    rawPending531 s q (exactPriorPortTape531 a).table 0 = .reopenHead ∧
    Nonempty (CompletedHeadReceipt531 PriorSource406 (liftState s) (priorPortAuthority531 a)
      (outputSite531 a.selected.invocation.chosen.need.producer a.selected.invocation.chosen.need.ordinal)) := by
  refine ⟨?_,⟨priorCompletedReceipt531 a⟩⟩
  apply (independent_receipt_reopens_only_after_raw_safety531 ..).mpr
  exact ⟨a.selected.invocation.chosen.rootSafe,
    .inr ⟨1,(show 1 ∈ List.range 2 from by decide),Or.inr (.step rfl),rfl⟩⟩

theorem exact_old_port_address_cannot_move_to_another_occurrence_with_the_same_target531
    {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w)
    {site : PhysicalSite531} (outside : site.occurrence ≠ a.selected.invocation.chosen.need.producer.occurrence) :
    ¬ Nonempty (CompletedHeadReceipt531 PriorSource406 (liftState s) (priorPortAuthority531 a) site) := by
  rintro ⟨b⟩
  exact outside (congrArg PhysicalSite531.occurrence b.allowed.1)

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
