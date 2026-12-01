import Yulang.GeneralDeclarativeI65I74G07ActualNameC415Packet511

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open Checker408 (Problem)
open ClosedResidual415 (ClosedWire VerifiedClosed replayClosed415)

def replayComputedDenseC415512 (p : Problem) : Option (VerifiedClosed p) :=
  (computeHistoricalC415CompactPacket511 p).bind (replayClosed415 p)

def replayComputedSparseC415512 (p : Problem) : Option (VerifiedClosed p) :=
  (computeActualNameSparseC415Packet511 p).bind (replaySparseC415Direct511 p)

theorem computed_dense_c415_returns_exactly_any_historical_verified_object512
    (p : Problem) (v : VerifiedClosed p) :
    replayComputedDenseC415512 p = some v ↔ ∃ w, replayClosed415 p w = some v := by
  constructor
  · intro got
    obtain ⟨w,_,accepted⟩ := Option.bind_eq_some_iff.mp got
    exact ⟨w,accepted⟩
  · rintro ⟨old,accepted⟩
    have scope :=
      (discovery_and_four_rank_checks_are_exactly_the_historical_C415_wire_scope511 p v).mp ⟨old,accepted⟩
    obtain ⟨w,built,done⟩ := all_historical_c415_source_objects_have_a_computed_compact_packet511 scope.1 scope.2
    exact Option.bind_eq_some_iff.mpr ⟨w,built,done⟩

theorem computed_sparse_c415_returns_exactly_any_historical_verified_object512
    (p : Problem) (v : VerifiedClosed p) :
    replayComputedSparseC415512 p = some v ↔ ∃ w, replayClosed415 p w = some v :=
  Option.bind_eq_some_iff.trans (the_no_dense_producer_reaches_every_exact_old_C415_source_object511 p v)

theorem dense_and_actual_name_computed_c415_replays_are_pointwise_identical512 (p : Problem) :
    replayComputedDenseC415512 p = replayComputedSparseC415512 p := by
  have each (v : VerifiedClosed p) :
      replayComputedDenseC415512 p = some v ↔ replayComputedSparseC415512 p = some v :=
    (computed_dense_c415_returns_exactly_any_historical_verified_object512 p v).trans
      (computed_sparse_c415_returns_exactly_any_historical_verified_object512 p v).symm
  cases dense : replayComputedDenseC415512 p with
  | some v => exact ((each v).mp dense).symm
  | none =>
    cases sparse : replayComputedSparseC415512 p with
    | none => rfl
    | some v => exact (dense.symm.trans ((each v).mpr sparse))

theorem dense_and_actual_name_producers_fail_on_exactly_the_same_old_c415_inputs512
    (p : Problem) :
    replayComputedDenseC415512 p = none ↔ replayComputedSparseC415512 p = none := by
  rw [dense_and_actual_name_computed_c415_replays_are_pointwise_identical512]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
