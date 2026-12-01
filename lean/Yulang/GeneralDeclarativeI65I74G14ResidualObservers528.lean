import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeRecordMask330

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (InInterval)
open CommonNominalFullCarrier (Ty Row mask observeTy)
open CommonNominalFullDemand (Environment Observation ProbeAt)
open GeneralDeclarativeRecordChannel330 (channel)
open GeneralDeclarativeEndpointRecord336 (mask_below)

theorem a_retained_residual_reads_the_exact_mask_of_the_same_real_record_center528
    {s q} {f : AuthoredBodyFrame393 s q} {i} (o : OriginalProjection528 f i)
    (m : Model) (lane : o.lane = .residual) {v : Ty}
    (read : readActualProjection528 o.wire m = some v) :
    v = mask [o.label] (m.assignment q.demand.arguments[o.argumentOrdinal].center).1 := by
  apply Option.some.inj
  rw [← read]
  simp [readActualProjection528,OriginalProjection528.wire,lane,ProjectionLane528.hidden]

theorem residual_preserves_every_other_required_or_optional_record_observer_at_every_depth528
    {s q} {f : AuthoredBodyFrame393 s q} {i} (o : OriginalProjection528 f i)
    (m : Model) (lane : o.lane = .residual) {v : Ty}
    (read : readActualProjection528 o.wire m = some v)
    {key : Nat} (other : key ≠ o.label) (depth rank : Nat) (env : Environment Row)
    (optional : Bool) (obs : Observation Row) :
    ProbeAt Common.rowLe rank env (observeTy depth v) (channel optional key obs) ↔
      ProbeAt Common.rowLe rank env
        (observeTy depth (m.assignment q.demand.arguments[o.argumentOrdinal].center).1)
        (channel optional key obs) := by
  rw [a_retained_residual_reads_the_exact_mask_of_the_same_real_record_center528 o m lane read]
  exact GeneralDeclarativeRecordMask330.other other depth rank env _ optional obs

theorem after_the_exact_residual_any_further_model_mask_preserves_its_original_endpoint_interval528
    {s q} {f : AuthoredBodyFrame393 s q} {i} (o : OriginalProjection528 f i)
    (m : Model) (lane : o.lane = .residual) {v : Ty}
    (inside : BoundAtOriginalEndpoints528 o m v) (extra : List Nat) :
    InInterval (mask extra (mask [o.label] (EndpointHead423.value o.observed.lower m)))
      (mask extra (mask [o.label] (EndpointHead423.value o.observed.upper m))) (mask extra v) := by
  simp only [BoundAtOriginalEndpoints528,lane] at inside
  exact ⟨mask_below extra inside.1,mask_below extra inside.2⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
