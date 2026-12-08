import Yulang.I146CorrelatedLocalSyntaxC699

/-! Exact closure for a formal whose value also flows to the output.
Clipping is internal and does not expose call constraints in a scheme. -/
namespace Yulang.I146.C699.Local

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call CallArrows conjunction_is_lower_for_all)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Clamp (VE upper_left upper_right code_equiv)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)

theorem stable_meet_eval (s : Nat) (ρ : Port n → Computation) (j : Nat) (cs : List (Call n))
    (guard : noDemandMentions j cs = true) (x : Computation) :
    (finMeet cs).eval Common.model (decode s (plug ρ j x)) =
      (finMeet cs).eval Common.model (decode s ρ) := by
  rw [demand_eval,demand_eval]
  congr 2
  apply List.map_congr_left
  intro c m
  exact stable_call_pair s ρ j x c ((noDemandMentions_iff j cs).mp guard c m)

def clipped (s : Nat) (ρ : Port n → Computation) (j : Nat) (cs : List (Call n)) (x : Computation) :
    Computation :=
  (clipCode j cs).eval Common.model (decode s (plug ρ j x))

theorem clipped_eval (s : Nat) (ρ : Port n → Computation) (j : Nat) (cs : List (Call n))
    (guard : noDemandMentions j cs = true) (x : Computation) :
    clipped s ρ j cs x = (.inter x.1 ((finMeet cs).eval Common.model (decode s ρ)),x.2) := by
  change (CommonSyntax.Layer.inter (plug ρ j x (.site j)).1
    ((finMeet cs).eval Common.model (decode s (plug ρ j x))),(plug ρ j x (.site j)).2) = _
  rw [plug_at,stable_meet_eval s ρ j cs guard]
  rfl

theorem clipping_fits (s : Nat) (ρ : Port n → Computation) (j : Nat) (cs : List (Call n))
    (guard : noDemandMentions j cs = true) (x : Computation) :
    Fits s (plug ρ j (clipped s ρ j cs x)) (clipped s ρ j cs x) cs := by
  apply (fits_local_independent s ρ j _ cs guard).mpr
  apply (fits_map s ρ _ cs).mpr
  apply (conjunction_is_lower_for_all _ _).mp
  rw [← demand_eval,clipped_eval s ρ j cs guard]
  exact upper_right _ _

theorem clipping_existing_value_equiv (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (x : Computation) (guard : noDemandMentions j cs = true)
    (admissible : Fits s (plug ρ j x) x cs) :
    VE (clipped s ρ j cs x).1 x.1 ∧ (clipped s ρ j cs x).2 = x.2 := by
  have fits0 := (fits_local_independent s ρ j x cs guard).mp admissible
  have lower := (conjunction_is_lower_for_all _ _).mpr ((fits_map s ρ x cs).mp fits0)
  rw [← demand_eval] at lower
  rw [clipped_eval s ρ j cs guard]
  exact ⟨⟨upper_left _ _,(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,lower⟩⟩,rfl⟩

theorem substituted_local (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (dom body : Code n) (x : Computation) :
    (body.subst (assign j dom)).eval Common.model (decode s (plug ρ j x)) =
      body.eval Common.model
        (decode s (plug ρ j (dom.eval Common.model (decode s (plug ρ j x))))) := by
  rw [CompTerm.eval_subst]
  congr 1
  funext q
  by_cases h : q = localKey j
  · subst q
    unfold assign
    simp only [ite_true]
    change _ = plug ρ j _ (.site j)
    rw [plug_at]
  · simp only [assign,h,ite_false]
    change decode s (plug ρ j x) q = _
    rw [plug_name_else s ρ j x q h,plug_name_else s ρ j _ q h]

theorem correlated_arrow_eval (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (body : Code n) (x : Computation) :
    (correlatedArrow j cs body).eval Common.model (decode s (plug ρ j x)) =
    fnValue (clipped s ρ j cs x)
      (body.eval Common.model (decode s (plug ρ j (clipped s ρ j cs x)))) rowEmpty := by
  change fnValue (clipped s ρ j cs x)
      ((body.subst (assign j (clipCode j cs))).eval Common.model (decode s (plug ρ j x))) rowEmpty = _
  rw [substituted_local]
  rfl

theorem plug_both_equiv (s : Nat) (ρ : Port n → Computation) (j : Nat) (x y : Computation)
    (value : VE x.1 y.1) (row : x.2 = y.2) :
    (∀ k, VE (decode s (plug ρ j x) k).1 (decode s (plug ρ j y) k).1) ∧
      (∀ k, (decode s (plug ρ j x) k).2 = (decode s (plug ρ j y) k).2) := by
  constructor
  · intro k
    by_cases eq : k = localKey j
    · subst k
      change VE (plug ρ j x (.site j)).1 (plug ρ j y (.site j)).1
      rw [plug_at,plug_at]
      exact value
    · rw [plug_name_else s ρ j x k eq,plug_name_else s ρ j y k eq]
      exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  · intro k
    by_cases eq : k = localKey j
    · subst k
      change (plug ρ j x (.site j)).2 = (plug ρ j y (.site j)).2
      rw [plug_at,plug_at]
      exact row
    · rw [plug_name_else s ρ j x k eq,plug_name_else s ρ j y k eq]

theorem correlated_local_exact (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (body : Code n)
    (holds : noDemandMentions j cs = true) (allowed : Existing body.ty) (out : Computation) :
    BeforeLocal s ρ j cs body out ↔ AfterLocal s ρ j (correlatedArrow j cs body) out := by
  constructor
  · rintro ⟨x,fitting,upper⟩
    refine ⟨x,?_⟩
    rw [correlated_arrow_eval]
    obtain ⟨equal,rows⟩ := clipping_existing_value_equiv s ρ j cs x holds fitting
    have inside := plug_both_equiv s ρ j (clipped s ρ j cs x) x equal rows
    have both := code_equiv _ _ inside.2 inside.1 body allowed
    have rowsBack : Common.rowLe x.2 (clipped s ρ j cs x).2 := rows.symm ▸ Common.rowLe_refl _
    exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨⟨equal.2,rowsBack⟩,both.1,Common.rowLe_refl _⟩) upper
  · rintro ⟨x,upper⟩
    refine ⟨clipped s ρ j cs x,clipping_fits s ρ j cs holds x,?_⟩
    rwa [correlated_arrow_eval] at upper

theorem close_with_value_exact (s : Nat) (ρ : Port n → Computation) (j : Nat)
    (cs : List (Call n)) (body code : Code n)
    (got : closeWithValue j cs body = some code) (out : Computation) :
    BeforeLocal s ρ j cs body out ↔ AfterLocal s ρ j code out := by
  rcases close_value_syntax j cs body code got with old | ⟨guard,vis,e⟩
  · exact local_arrow_exact s ρ j cs body code old out
  · subst code
    exact correlated_local_exact s ρ j cs body guard vis out

end Yulang.I146.C699.Local
