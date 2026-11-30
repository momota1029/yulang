import Yulang.GeneralDeclarativeI65I74G18Read532
import Yulang.GeneralDeclarativeI65I74CompletedLowerEntry438

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open CompletedEntry438 (Wire438 Replay438)
open OriginalHandoff530 (traceRows530 eventRows530)
open RetainedFull445 (eventRow)

theorem root_output_stays_at_its_original_output_ordinal532
    {R : SourcePrimitives} {s : State} {q t e}
    (source : SourceTrace R s q t (some e)) (i : Fin q.demand.outputs.length) :
    (traceRows530 source)[i.val]? = some (eventRow e i) := by
  cases source with
  | selected event _ _ _ forest =>
    change (eventRows530 e ++ OriginalHandoff530.forestRows530 forest)[i.val]? =
      some (eventRow e i)
    rw [List.getElem?_append_left]
    · simp [eventRows530]
    · simp [eventRows530,i.isLt]

def completedRootPin532 {R : SourcePrimitives} (pre : FullState)
    (seed : OriginalCompleted532 R pre.base) : PositionalRetention532 pre (completedRootOutput532 seed) :=
  ⟨pre.retained.length+seed.need.ordinal.val,Nat.le_add_right ..,by
    change (pre.retained ++ traceRows530 seed.seen.source)[pre.retained.length+seed.need.ordinal.val]? = _
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact root_output_stays_at_its_original_output_ordinal532 seed.seen.source seed.need.ordinal⟩

def c438Original532 {s : State} {q : Request} {w : Wire438}
    (old : Replay438 s q w) : OriginalCompleted532 PriorSource406 s :=
  ⟨old.selected.invocation.chosen.need,old.selected.invocation.chosen.producer⟩

def c438Port532 {s : State} {q : Request} {w : Wire438}
    (a : Replay438 s q w) : OriginalPort532 (liftState s) q (completedRootOutput532 (c438Original532 a)) := by
  let c := a.selected.invocation.chosen
  let input : Fin q.demand.arguments.length := ⟨0,by simp [c.gate.exactArg]⟩
  have exactArg : q.demand.arguments[input] = c.gate.arg := by
    have h : q.demand.arguments[input.val]? = some c.gate.arg := by
      simp [input,c.gate.exactArg]
    rw [List.getElem?_eq_getElem input.isLt] at h
    exact Option.some.inj h
  refine ⟨input,c.gate.arg,congrArg (·.lower) exactArg.symm,congrArg (·.upper) exactArg.symm,
    a.selected.head.other,a.selected.head.other,?_,completedRootPin532 _ _⟩
  let old := c.gate.required
  have same : (completedRootOutput532 (c438Original532 a)).need = c.need := by
    change OutputNeed.mk c.need.producer c.need.dictionary c.need.ordinal
      (c.producer.event.outputs c.need.ordinal).receipt = c.need
    rw [c.producer.sameTypedOutput]
  rw [same]
  exact old

theorem original_C438_root_can_be_reused_only_with_a_separately_supplied_current_grant532
    {s : State} {q : Request} {w : Wire438} (a : Replay438 s q w) (epoch : Nat) :
    let port := c438Port532 a
    readOriginalPort532 port epoch [port.record epoch] (port.record epoch) = .reopened ∧
    readOriginalPort532 port epoch [] (port.record epoch) ≠ .reopened := by
  intro port
  let yes : ExactPortCatalogue532 port epoch True := ⟨[port.record epoch],by simp⟩
  let no : ExactPortCatalogue532 port epoch False := ⟨[],by simp⟩
  exact ⟨(original_port_reopening_reflects_current_supplied_authority532 port epoch yes _).mpr
    ⟨a.selected.invocation.chosen.rootSafe,rfl,True.intro⟩,
    fun h => ((original_port_reopening_reflects_current_supplied_authority532 port epoch no _).mp h).2.2⟩

theorem previous_public_C438_witnesses_are_not_reinterpreted532
    (p : Check408.Problem) (r : Check408.Result) (w : PendingAssociated434.Witness) :
    CompletedEntry438.check p r (.previous w) = PendingAssociated434.check p r w :=
  CompletedEntry438.previous_R17_entry_is_unchanged438 p r w

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
