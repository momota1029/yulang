import Yulang.I146NegativeCertificateC700

/-! Instead of assuming a compound outward argument is covariant,
rewrite the actual argument code with the same clipped valuation
that the returned closure uses. This theorem allows negative
occurrences in outward inputs, subject to real lexical freshness. -/
namespace Yulang.I146.C700.Relocation

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (assign clipCode clipped clipped_eval plug plug_else callPair Fits
  substituted_local noDemandMentions clipping_fits clipping_existing_value_equiv plug_both_equiv
  correlatedArrow correlated_arrow_eval)
open Yulang.I145.C697.Clamp (code_equiv)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I146.C699.Local.Seed.Transport (narrow_captured_call)
open Common (rowEmpty)

def rewire (slot : Nat) (inner : List (Call n)) (q : Call n) : Call n :=
  ⟨q.input.subst (assign slot (clipCode slot inner)),q.site⟩

theorem rewired_call_evaluates_at_narrower_formal (s : Nat) (ρ : Port n → Computation)
    (j : Nat) (inner : List (Call n)) (q : Call n) (separate : q.site ≠ j)
    (raw : Computation) :
    callPair s (plug ρ j raw) (rewire j inner q) =
      callPair s (plug ρ j (clipped s ρ j inner raw)) q := by
  have neq : Port.site q.site ≠ (Port.site j : Port n) := fun eq => separate (Port.site.inj eq)
  have left : plug ρ j raw (.site q.site) = ρ (.site q.site) := plug_else _ _ _ _ neq
  have right : plug ρ j (clipped s ρ j inner raw) (.site q.site) = ρ (.site q.site) :=
    plug_else _ _ _ _ neq
  change ((q.input.subst (assign j (clipCode j inner))).eval Common.model (decode s (plug ρ j raw)),
    plug ρ j raw (.site q.site)) =
    (q.input.eval Common.model (decode s (plug ρ j (clipped s ρ j inner raw))),
      plug ρ j (clipped s ρ j inner raw) (.site q.site))
  rw [left,right,substituted_local]
  rfl

theorem rewired_ledger_exact (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (inner outer : List (Call n)) (raw f : Computation) (separate : ∀ q ∈ outer, q.site ≠ j) :
    Fits s (plug ρ j raw) f (outer.map (rewire j inner)) ↔
      Fits s (plug ρ j (clipped s ρ j inner raw)) f outer := by
  constructor
  · intro h q mem
    have seen := h _ (List.mem_map.mpr ⟨q,mem,rfl⟩)
    rw [rewired_call_evaluates_at_narrower_formal s ρ j inner q (separate q mem) raw] at seen
    exact seen
  · intro h q mem
    obtain ⟨original,inside,rfl⟩ := List.mem_map.mp mem
    rw [rewired_call_evaluates_at_narrower_formal s ρ j inner original (separate original inside) raw]
    exact h original inside

theorem move_between_equivalent_formals (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (x y f : Computation) (outer : List (Call n))
    (sameRow : x.2 = y.2) (sameValue : Yulang.I145.C697.Clamp.VE x.1 y.1)
    (separate : ∀ q ∈ outer, q.site ≠ j) (well : ∀ q ∈ outer, Existing q.input.ty)
    (original : Fits s (plug ρ j x) f outer) :
    Fits s (plug ρ j y) f outer := by
  intro q inside
  have relations := plug_both_equiv s ρ j x y sameValue sameRow
  have inputs := code_equiv _ _ relations.2 relations.1 q.input (well q inside)
  have eq : Port.site q.site ≠ (Port.site j : Port n) := fun same => separate q inside (Port.site.inj same)
  have keepX := plug_else ρ j x (.site q.site) eq
  have keepY := plug_else ρ j y (.site q.site) eq
  have up := original q inside
  unfold callPair at up ⊢
  rw [keepX] at up
  rw [keepY]
  exact narrow_captured_call inputs.2 up

theorem joint_relocation_even_for_negative_inputs (s : Nat) (ρ : Port n → Computation)
    (j : Nat) (f : Computation) (inner outer : List (Call n)) (body : Code n)
    (ownedIndependent : noDemandMentions j inner = true)
    (outerSeparate : ∀ q ∈ outer, q.site ≠ j)
    (schemeTypes : ∀ q ∈ outer, Existing q.input.ty) (ordinaryBody : Existing body.ty)
    (out : Computation) :
    (∃ x, Fits s (plug ρ j x) x inner ∧ Fits s (plug ρ j x) f outer ∧
      Comp.le Common.model (fnValue x (body.eval Common.model (decode s (plug ρ j x))) rowEmpty) out)
    ↔ (∃ raw, Fits s (plug ρ j raw) f (outer.map (rewire j inner)) ∧
      Comp.le Common.model ((correlatedArrow j inner body).eval Common.model
        (decode s (plug ρ j raw))) out) := by
  constructor
  · rintro ⟨x,owned,escape,observed⟩
    have ⟨eq,rowEq⟩ := clipping_existing_value_equiv s ρ j inner x ownedIndependent owned
    have transported := move_between_equivalent_formals s ρ j x (clipped s ρ j inner x) f outer rowEq.symm
      ⟨eq.2,eq.1⟩ outerSeparate schemeTypes escape
    refine ⟨x,(rewired_ledger_exact s ρ j inner outer x f outerSeparate).mpr transported,?_⟩
    rw [correlated_arrow_eval]
    have related := plug_both_equiv s ρ j (clipped s ρ j inner x) x eq rowEq
    have bodyEq := code_equiv _ _ related.2 related.1 body ordinaryBody
    have contraRow : Common.rowLe x.2 (clipped s ρ j inner x).2 :=
      rowEq.symm ▸ Common.rowLe_refl _
    exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨⟨eq.2,contraRow⟩,bodyEq.1,Common.rowLe_refl _⟩) observed
  · rintro ⟨raw,external,observed⟩
    rw [correlated_arrow_eval] at observed
    exact ⟨clipped s ρ j inner raw,clipping_fits s ρ j inner ownedIndependent raw,
      (rewired_ledger_exact s ρ j inner outer raw f outerSeparate).mp external,observed⟩

end Yulang.I146.C700.Relocation
