import Yulang.I146C700Conformance

/-! Parametric internal handoff. Resume consumes the very residual
returned by the previous step; not selecting a layer is not a reason
to replace that residual. This is not the one fixed exterior. -/
namespace Yulang.I146.C700.Certified

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation Scheme Outcome Residual)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models outcome_refutation)
open Yulang.I146.C700.Profile (DataSlice)
open Yulang.I146.C700.BoolLedger (wrongGuard)
open Yulang.I144.C690.Controls (unionFixture)
open Yulang.I143.C689.MinimalUnionCounterexample (typed witness)

def advance (L : Layer) (i : Program s n) (incoming : Outcome i) : Outcome i :=
  match incoming with
  | .deferred actual =>
    if belongs : L.test i = true then .returned [L.scheme i belongs]
    else if refuted : negative i = true then .rejected (negative_models i refuted)
    else .deferred actual
  | other => other

theorem advance_only_uses_actual_residual (L : Layer) (i : Program s n) (incoming : Outcome i)
    (h : ∀ r : Residual i, incoming ≠ .deferred r) :
    advance L i incoming = incoming := by
  cases incoming with
  | returned _ | rejected _ => rfl
  | deferred f => exact False.elim (h f rfl)

theorem task_support_makes_single_checked_result (L : Layer) (i : Program s n)
    (incoming : Outcome i) (r : Residual i) (actual : incoming = .deferred r)
    (supported : L.test i = true) :
    advance L i incoming = .returned [L.scheme i supported] ∧
      ∀ v out, r.Holds v out ↔ (L.scheme i supported).Up v out := by
  rw [actual]
  exact ⟨by simp [advance,supported],
    fun v out => (deferred_models r v out).trans (L.everyModel i supported v out)⟩

theorem keeping_actual_unhandled_models (L : Layer) (i : Program s n)
    (incoming : Outcome i) (r : Residual i) (actual : incoming = .deferred r)
    (unsupported : L.test i = false) (v : Valuation i) (known : Computation)
    (hasModel : r.Holds v known) :
    advance L i incoming = .deferred r ∧ ∀ v out, r.Holds v out ↔ Typed i v out := by
  have no : negative i ≠ true := fun proof => negative_models i proof v known
    ((deferred_models r v known).mp hasModel)
  exact ⟨by simp [actual,advance,unsupported,no],deferred_models r⟩

theorem advance_refutations_are_sound (L : Layer) (i : Program s n) (incoming : Outcome i)
    (cert : (advance L i incoming).isRejected = true) (v : Valuation i) (out : Computation) :
    ¬ Typed i v out :=
  outcome_refutation (advance L i incoming) cert v out

def prepare (i : Program s n) : Outcome i := .deferred (original i)

theorem ground_data_from_actual_prepare (i : Yulang.I142.C677.Input s) (supported : DataSlice i) :
    ∃ a : Scheme (Program.ground (n := n) i),
      advance dataLayer (.ground i) (prepare (.ground i)) = .returned [a] ∧
        ∀ out, (original (Program.ground (n := n) i)).Holds () out ↔ a.Up () out := by
  have ready : dataLayer.test (Program.ground (n := n) i) = true := supported
  have handoff := task_support_makes_single_checked_result dataLayer (.ground i) (prepare (.ground i))
    (original (.ground i)) rfl ready
  exact ⟨dataLayer.scheme (.ground i) ready,handoff.1,handoff.2 ()⟩

theorem actual_unsupported_union_packet_retained :
    let i : Program 1 1 := .ground unionFixture
    advance dataLayer i (prepare i) = prepare i ∧ (original i).Holds () witness := by
  dsimp only
  have h := (deferred_models (original (Program.ground (n := 1) unionFixture)) () witness).mpr typed
  exact ⟨(keeping_actual_unhandled_models dataLayer (.ground unionFixture) (prepare (.ground unionFixture))
    (original (.ground unionFixture)) rfl rfl () witness h).1,h⟩

end Yulang.I146.C700.Certified
