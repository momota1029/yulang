import Yulang.I143RankBoundary681

namespace Yulang.I143.C681.RankBoundaryAudit
open Common (rowLe)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open ArgumentProjection (knownDomain)
open Rectangles (T)

private def result : T := .base .unit
private def incoming (x : T) : T := .arrow x Common.rowEmpty result Common.rowEmpty
private def a : T := incoming (.base .bool)
private def b : T := incoming (.base .unit)

theorem zero_can_miss_argument : ProducerLeAt rowLe 0 a b :=
  (RankBoundary.zero_ignores_input a _ _ _ _ _).mp
    ((producerLeAt_iff_probe 0 _ _).mpr (fun _ _ h => h))

theorem one_detects_argument : ¬ ProducerLeAt rowLe 1 a b := by
  intro bad
  let e : CommonFinite.Environment Common.Row := ⟨fun _ => .base .unit,fun _ => []⟩
  have target : ProbeAt rowLe 1 e b (.arrowArgument 0) := fun _ _ h => h
  have source := (producerLeAt_iff_probe 1 _ _).mp bad e (.arrowArgument 0) target
  have wrong := source e (.base .bool) rfl
  exact Inference.Base.noConfusion wrong

private def readInput (x : T) : Option Inference.Base :=
  match x with
  | .arrow (.arrow (.base base) _ _ _) _ _ _ => some base
  | _ => none

theorem domain_depth_two_can_see_the_binder :
    Common.observeTy 2 (knownDomain (.base .bool)) ≠
      Common.observeTy 2 (knownDomain (.base .unit)) := by
  intro equal
  have heads := congrArg readInput equal
  change some Inference.Base.bool = some Inference.Base.unit at heads
  exact Inference.Base.noConfusion (Option.some.inj heads)

end Yulang.I143.C681.RankBoundaryAudit

#print axioms Yulang.I143.C681.RankPackets.out_exact_mask
#print axioms Yulang.I143.C681.RankPackets.union_probe
#print axioms Yulang.I143.C681.RankPackets.result_forces
#print axioms Yulang.I143.C681.RankPackets.source_arrow
#print axioms Yulang.I143.C681.RankPackets.target_arrow
#print axioms Yulang.I143.C681.RankPackets.repeat_domain
#print axioms Yulang.I143.C681.RankBoundary.zero_ignores_input
#print axioms Yulang.I143.C681.RankBoundary.shallow
#print axioms Yulang.I143.C681.RankBoundary.rank_zero
#print axioms Yulang.I143.C681.RankBoundary.rank_one
#print axioms Yulang.I143.C681.RankBoundary.guard_exact
#print axioms Yulang.I143.C681.RankBoundary.real_split
#print axioms Yulang.I143.C681.RankBoundaryAudit.zero_can_miss_argument
#print axioms Yulang.I143.C681.RankBoundaryAudit.one_detects_argument
#print axioms Yulang.I143.C681.RankBoundaryAudit.domain_depth_two_can_see_the_binder
