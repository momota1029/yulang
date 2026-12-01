import Yulang.GeneralDeclarativeI65I74G14Goal528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open RetainedFull445 (FullProblem)

def produceProjectionTape528 {s q} {f : AuthoredBodyFrame393 s q}
    (sources : ∀ i : Fin q.demand.outputs.length, OriginalProjection528 f i) : List ProjectionWire528 :=
  List.ofFn fun i => (sources i).wire

def checkProjectionTape528 {s q} {f : AuthoredBodyFrame393 s q}
    (sources : ∀ i : Fin q.demand.outputs.length, OriginalProjection528 f i) (rows : List ProjectionWire528) : Bool :=
  decide (rows = produceProjectionTape528 sources)

theorem checker_reflects_exact_original_occurrence_mask_channel_and_target_tape528
    {s q} {f : AuthoredBodyFrame393 s q}
    (sources : ∀ i : Fin q.demand.outputs.length, OriginalProjection528 f i) (rows : List ProjectionWire528) :
    checkProjectionTape528 sources rows = true ↔ ExactProjectionTape528 sources rows := by
  simp [checkProjectionTape528,produceProjectionTape528,ExactProjectionTape528]

theorem every_accepted_projection_ordinal_is_the_actual_original_wire528
    {s q} {f : AuthoredBodyFrame393 s q}
    {sources : ∀ i : Fin q.demand.outputs.length, OriginalProjection528 f i} {rows : List ProjectionWire528}
    (h : ExactProjectionTape528 sources rows) (i : Fin q.demand.outputs.length) :
    rows[i.val]? = some (sources i).wire := by
  change rows = List.ofFn (fun j => (sources j).wire) at h
  subst rows
  rw [List.getElem?_eq_getElem (by simp)]
  simp

theorem the_original_field_exposed_as_a_projection_is_not_the_original_hidden_tail528
    {s q} {f : AuthoredBodyFrame393 s q} {i}
    (o : OriginalProjection528 f i) :
    (o.lane = .residual → o.eq.rhs = .var o.tailBinder ∧ o.eq.rhs ≠ .var o.fieldBinder) ∧
    (o.lane ≠ .residual → o.eq.rhs = .var o.fieldBinder ∧ o.eq.rhs ≠ .var o.tailBinder) := by
  constructor
  · intro yes
    have bind := o.use
    simp [yes] at bind
    exact ⟨bind,by simp [bind,Ne.symm o.distinct]⟩
  · intro no
    have bind := o.use
    simp [no] at bind
    exact ⟨bind,by simp [bind,o.distinct]⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
