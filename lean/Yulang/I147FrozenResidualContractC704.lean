import Yulang.I147FrozenCoverageProofsC704
import Yulang.I147ExteriorControlsC704

/-! Direct consequences at the frozen boundary. In particular a typed
program outside the fragment keeps exactly the packet emitted at begin,
including every model; this is not an assertion about display failure. -/
namespace Yulang.I147.C704.Fixed

open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Outcome Typed Valuation)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open CommonEffectRequestGeneration (Computation)

theorem outside_live_source_retains_the_actual_packet_with_all_models
    (p : Program s n) (outside : ¬ FPrime p)
    (live : ∃ (v : Valuation p) (out : Computation), Typed p v out) :
    begin p = .deferred (original p) ∧ run p = begin p ∧
      ∀ (v : Valuation p) (out : Computation), (original p).Holds v out ↔ Typed p v out := by
  obtain ⟨v,out,typed⟩ := live
  refine ⟨rfl,?_,deferred_models _⟩
  exact valid_out_of_scope_is_the_exact_same_input_residual p (original p) outside v out
    ((deferred_models (original p) v out).mpr typed)

theorem inside_live_source_consumes_the_actual_packet_with_all_models
    (p : Program s n) (inside : FPrime p)
    (live : ∃ (v : Valuation p) (out : Computation), Typed p v out) :
    ∃ a, begin p = .deferred (original p) ∧ run p = .returned [a] ∧
      ∀ (v : Valuation p) (out : Computation), (original p).Holds v out ↔ a.Up v out := by
  apply actual_choice_is_replayed_from_the_real_packet p inside _ live
  apply Option.isSome_iff_exists.mp
  exact every_selected_source_gets_an_actual_checked_scheme p
    ((Bool.and_eq_true_iff.mp (show accepts p = true from inside)).2)

theorem a_scope_miss_without_an_independent_refutation_stays_deferred
    (p : Program s n) (off : accepts p = false)
    (noIndependentRefutation : Yulang.I146.C700.Certified.negative p = false) :
    run p = .deferred (original p) := by
  simp [run,begin,Yulang.I146.C700.Certified.prepare,resume,off,noIndependentRefutation]

end Yulang.I147.C704.Fixed
