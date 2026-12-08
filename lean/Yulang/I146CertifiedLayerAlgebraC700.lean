import Yulang.I146NegativeCertificateC700

/-! Internal assembly lemma, not a fixed exterior or a final F'.
Independently justified syntax lanes can be combined without polling
an unchecked candidate. Unknown inputs keep their actual source
residual; a proved-negative input is the only way to reject them. -/
namespace Yulang.I146.C700.Certified

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Valuation Typed Scheme Outcome Residual Admissible)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models outcome_refutation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I145.C697.Emitter.FiniteAdapter (signal)
open Yulang.I146.C700.Profile (sourceProfile DataSlice dataReadback data_slice_total_exact)
open Yulang.I146.C700.NoType (invalid applies_to_all_input_bindings)

def modelOf (r : Readback (Port n)) (s : Nat) (env : Port n → Computation) : Computation :=
  r.display.code.eval Common.model (signal r.order (decode s env))

def groundScheme (i : Input s) (r : Readback (Port n))
    (models : ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out) :
    Scheme (Program.ground (n := n) i) where
  form := .packed
  Params := Port n → Computation
  instantiate := fun _ ρ => modelOf r s ρ
  sound := fun _ ρ => (models (modelOf r s ρ)).mpr
    ⟨ρ,Yulang.I143.C679.LetEta.comp_refl _⟩

structure Layer where
  test : ∀ {s n}, Program s n → Bool
  scheme : ∀ {s n} (i : Program s n), test i = true → Scheme i
  everyModel : ∀ {s n} (i : Program s n) (h : test i = true) v out,
    Typed i v out ↔ (scheme i h).Up v out

def dataTest : Program s n → Bool
  | .ground i => sourceProfile i
  | .family _ => false

private def dataScheme : ∀ {s n} (i : Program s n), dataTest i = true → Scheme i
  | _,_,.ground i,inside =>
    match found : dataReadback i with
    | some r => groundScheme i r (by
        obtain ⟨q,yes,models⟩ := data_slice_total_exact i (show DataSlice i from inside)
        have eq := Option.some.inj (yes.symm.trans found)
        subst q
        exact models)
    | none => False.elim (by
        obtain ⟨q,yes,_⟩ := data_slice_total_exact i (show DataSlice i from inside)
        rw [found] at yes
        cases yes)
  | _,_,.family _,inside => False.elim (by cases inside)

theorem data_scheme_exact (i : Program s n) (h : dataTest i = true)
    (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (dataScheme i h).Up v out := by
  cases i with
  | family i => cases h
  | ground i =>
    obtain ⟨r,found,models⟩ := data_slice_total_exact (n := n) i (show DataSlice i from h)
    simp only [dataScheme]
    split
    · rename_i candidate present
      have same : candidate = r := Option.some.inj (present.symm.trans found)
      subst candidate
      exact models out
    · rename_i missing
      rw [found] at missing
      cases missing

def dataLayer : Layer := ⟨dataTest,dataScheme,data_scheme_exact⟩

def orTest (L R : Layer) (i : Program s n) : Bool := L.test i || R.test i

def combineScheme (L R : Layer) (i : Program s n) (h : orTest L R i = true) : Scheme i :=
  if chosen : L.test i = true then L.scheme i chosen else
    R.scheme i ((Bool.or_eq_true_iff.mp h).resolve_left chosen)

theorem combine_every_model (L R : Layer) (i : Program s n) (h : orTest L R i = true)
    (v : Valuation i) (out : Computation) :
    Typed i v out ↔ (combineScheme L R i h).Up v out := by
  unfold combineScheme
  split
  · exact L.everyModel i _ v out
  · exact R.everyModel i _ v out

def combine (L R : Layer) : Layer := ⟨orTest L R,combineScheme L R,combine_every_model L R⟩

def negative : Program s n → Bool
  | .ground i => invalid i.declarations i.body
  | .family _ => false

theorem negative_models (i : Program s n) (h : negative i = true) (v : Valuation i) (out : Computation) :
    ¬ Typed i v out := by
  cases i with
  | family i => cases h
  | ground i =>
    intro typed
    exact applies_to_all_input_bindings i h ⟨out,typed⟩

def assembled (L : Layer) (i : Program s n) : Outcome i :=
  if yes : L.test i = true then .returned [L.scheme i yes]
  else if refuted : negative i = true then .rejected (negative_models i refuted)
  else .deferred (original i)

theorem assembly_one_scheme (L : Layer) (i : Program s n) (h : L.test i = true) :
    ∃ a ∈ (assembled L i).results, ∀ v out, Typed i v out ↔ a.Up v out := by
  refine ⟨L.scheme i h,?_,L.everyModel i h⟩
  simp [assembled,h,Outcome.results]

theorem assembly_exact_on_test (L : Layer) (i : Program s n) (h : L.test i = true)
    (v : Valuation i) (out : Computation) :
    Typed i v out ↔ ∃ a ∈ (assembled L i).results, a.Up v out := by
  simp [assembled,h,Outcome.results,L.everyModel i h v out]

theorem assembly_rejection_safe_anywhere (L : Layer) (i : Program s n)
    (h : (assembled L i).isRejected = true) (v : Valuation i) (out : Computation) :
    ¬ Typed i v out := outcome_refutation (assembled L i) h v out

theorem unknown_typed_is_real_residual (L : Layer) (i : Program s n) (outside : L.test i = false)
    (v : Valuation i) (c : Computation) (typed : Typed i v c) :
    ∃ r, assembled L i = .deferred r ∧ ∀ v out, r.Holds v out ↔ Typed i v out := by
  have no : negative i ≠ true := fun known => negative_models i known v c typed
  exact ⟨original i,by simp [assembled,outside,no],fun v out => deferred_models _ v out⟩

end Yulang.I146.C700.Certified
