import Yulang.I147FrozenStatementsC704

/-! Proofs of observable properties of the fixed run. A caller does
not provide a typed scheme; returned schemes come from the actual
certified checker, and a failure retains the genuine source receipt. -/
namespace Yulang.I147.C704.Fixed

open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Outcome Residual Typed Valuation Scheme)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models outcome_refutation)
open Yulang.I146.C700.Certified (prepare negative negative_models)
open CommonEffectRequestGeneration (Computation)

theorem actual_start_is_the_original_residual (p : Program s n) :
    begin p = .deferred (original p) := rfl

theorem any_emitted_refutation_is_sound : RejectionSound := by
  intro s n p _ no v out
  exact outcome_refutation (run p) no v out

theorem rejection_has_no_models_even_without_a_syntax_hypothesis
    (p : Program s n) (no : (run p).isRejected = true) :
    ∀ v out, ¬ Typed p v out :=
  outcome_refutation (run p) no

theorem an_existing_typed_result_cannot_trigger_the_explicit_refuter
    (p : Program s n) (v : Valuation p) (out : Computation) (typed : Typed p v out) :
    negative p = false :=
  Bool.eq_false_iff.mpr (fun h => negative_models p h v out typed)

theorem valid_out_of_scope_is_the_exact_same_input_residual
    (p : Program s n) (r : Residual p) (outside : ¬ FPrime p)
    (v : Valuation p) (out : Computation) (typed : r.Holds v out) :
    resume p (.deferred r) = .deferred r := by
  have no : negative p = false := an_existing_typed_result_cannot_trigger_the_explicit_refuter p v out
    ((deferred_models r v out).mp typed)
  have gate : accepts p = false := Bool.eq_false_iff.mpr outside
  simp [resume,no,gate]

theorem actual_choice_is_replayed_from_the_real_packet
    (p : Program s n) (scope : FPrime p) (available : ∃ c, checkedChoice p = some c)
    (inhabited : ∃ v : Valuation p, ∃ out, Typed p v out) :
    ∃ c, begin p = .deferred (original p) ∧ run p = .returned [c] ∧
      ∀ v out, (original p).Holds v out ↔ c.Up v out := by
  obtain ⟨c,actual⟩ := available
  obtain ⟨v,out,typed⟩ := inhabited
  have no := an_existing_typed_result_cannot_trigger_the_explicit_refuter p v out typed
  refine ⟨c.scheme,rfl,?_,fun v out => (deferred_models _ v out).trans (c.exact v out)⟩
  have yes : accepts p = true := scope
  simp [run,begin,prepare,resume,yes,actual,no]

theorem every_actual_return_has_the_full_model_set
    (p : Program s n) (a : Scheme p) (returned : a ∈ (run p).results) :
    ∀ v out, Typed p v out ↔ a.Up v out := by
  by_cases no : negative p = true
  · simp [run,begin,prepare,resume,no,Outcome.results] at returned
  · by_cases gate : accepts p = true
    · cases found : checkedChoice p with
      | none => simp [run,begin,prepare,resume,no,gate,found,Outcome.results] at returned
      | some witness =>
        have same : a = witness.scheme := by
          simpa [run,begin,prepare,resume,no,gate,found,Outcome.results] using returned
        subst a
        exact witness.exact
    · simp [run,begin,prepare,resume,no,gate,Outcome.results] at returned

def Coverage : Prop :=
  ∀ (s n : Nat) (p : Program s n), Yulang.I144.C690.Interface.Admissible p → FPrime p →
    (∃ v : Valuation p, ∃ out : Computation, Typed p v out) → (checkedChoice p).isSome = true

theorem principal_reduces_to_real_public_coverage (available : Coverage) : Principal := by
  intro s n p valid scope live
  have returned := available s n p valid scope live
  obtain ⟨c,ran⟩ := Option.isSome_iff_exists.mp returned
  obtain ⟨result,_,ready,meaning⟩ := actual_choice_is_replayed_from_the_real_packet p scope ⟨c,ran⟩ live
  exact ⟨result,by rw [ready]; exact List.mem_singleton_self _,fun v out =>
    (deferred_models _ v out).symm.trans (meaning v out)⟩

theorem complete_exact_reduces_to_real_public_coverage (available : Coverage) : CompleteExact := by
  intro s n p valid scope v out
  constructor
  · intro typed
    obtain ⟨answer,mem,model⟩ := principal_reduces_to_real_public_coverage available s n p valid scope ⟨v,out,typed⟩
    exact ⟨answer,mem,(model v out).mp typed⟩
  · rintro ⟨answer,mem,above⟩
    exact (every_actual_return_has_the_full_model_set p answer mem v out).mpr above

end Yulang.I147.C704.Fixed
