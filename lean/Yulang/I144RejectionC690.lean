import Yulang.I144ControlsC690

/-! I-144(c), and soundness of the shared output interface. Auditable
evidence comes only from the independent syntax-refutation judgement
or from complete model coverage of a certified empty clause batch. -/
namespace Yulang.I144.C690.Rejection
open Fragment (Program F test)
open Interface (Outcome Typed Admissible Residual Valuation Scheme)
open EntryPoint (run)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)
open Yulang.I142.C677 (Declarative Input)
variable {s n : Nat}

theorem deferred_models {i : Program s n} (d : Residual i) (v : Valuation i) (out : Computation) :
    d.Holds v out ↔ Typed i v out := by
  cases d with
  | ground f models => exact models out
  | family => exact Iff.rfl

theorem outcome_refutation {i : Program s n} (ans : Outcome i)
    (h : ans.isRejected = true) (v : Valuation i) (out : Computation) :
    ¬ Typed i v out := by
  cases ans with
  | returned schemes => contradiction
  | deferred f => contradiction
  | rejected illegal => exact illegal v out

theorem all_inputs_rejection_safe (i : Program s n) (rejected : (run i).isRejected = true) :
    ∀ (v : Valuation i) (out : Computation), ¬ Typed i v out :=
  outcome_refutation (run i) rejected

theorem fixed_rejection_safe : EntryPoint.FixedRejectC690 :=
  fun _ _ i _ rejected => all_inputs_rejection_safe i rejected

theorem unhandled_is_own_residual (i : Program s n) (outside : test i = false) :
    run i = .deferred (EntryPoint.original i) := by simp [run,outside]

theorem unhandled_models (i : Program s n) (outside : test i = false)
    (v : Valuation i) (out : Computation) :
    ∃ r : Residual i, run i = .deferred r ∧ (r.Holds v out ↔ Typed i v out) :=
  ⟨EntryPoint.original i,unhandled_is_own_residual i outside,deferred_models _ v out⟩

theorem up_sound (i : Program s n) (a : Scheme i) (v : Valuation i) (out : Computation)
    (h : a.Up v out) : Typed i v out := by
  obtain ⟨p,above⟩ := h
  have source := a.sound v p
  cases i with
  | ground i => exact Yulang.I143.C687.Subsumption.declarative i _ out source above
  | family i => exact Yulang.I143.C687.Subsumption.typing source above

theorem returned_up_sound {i : Program s n} (v : Valuation i) (out : Computation)
    (h : ∃ a ∈ (run i).results, a.Up v out) : Typed i v out := by
  obtain ⟨a,_,above⟩ := h
  exact up_sound i a v out above

theorem source_no_result_of_rejected (i : Program s n) (h : (run i).isRejected = true) :
    ¬ ∃ v : Valuation i, ∃ out, Typed i v out := by
  rintro ⟨v,out,typed⟩
  exact all_inputs_rejection_safe i h v out typed

end Yulang.I144.C690.Rejection
