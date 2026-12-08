import Yulang.I146CovariantSeedBoundaryC699

/-! Executable outward guarding implies the algebraic monotonicity
needed by the actual closure code. The theorem quantifies over
arbitrary finite outward/inner ledgers, body, arity and valuation;
it does not assert a complete higher-order evaluator. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Emitter (eqTy eqRow eqTy_sound eqRow_sound)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Clamp (upper_left code_equiv)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C699.Local (Fits plug localKey plug_at plug_else stable_call_pair callPair
  independent_input noDemandMentions correlatedArrow correlated_arrow_eval clipped clipped_eval
  clipping_fits clipping_existing_value_equiv plug_both_equiv)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

theorem direct_input_has_same_pair {n : Nat} (slot : Nat) (input : Code n)
    (ty : eqTy input.ty (.var (localKey slot)) = true)
    (row : eqRow input.row (.var (localKey slot)) = true) :
    input = .var (localKey slot) :=
  by
    have V := eqTy_sound _ _ ty
    have R := eqRow_sound _ _ row
    cases input
    simp only [CompTerm.var,CompTerm.mk.injEq]
    exact ⟨V,R⟩

theorem raw_port_controls_outward_call (s : Nat) (ρ : Port n → Computation) (slot : Nat)
    (c : Call n) (guard : directOrAbsent slot c = true)
    {raw narrow f : Computation} (le : Comp.le Common.model narrow raw)
    (given : Common.Subtype f.1 (Comp.arrow Common.model
      (callPair s (plug ρ slot raw) c).1 (callPair s (plug ρ slot raw) c).2)) :
    Common.Subtype f.1 (Comp.arrow Common.model
      (callPair s (plug ρ slot narrow) c).1 (callPair s (plug ρ slot narrow) c).2) := by
  obtain ⟨elsewhere,depends⟩ := Bool.and_eq_true_iff.mp guard
  have resultElsewhere : c.site ≠ slot := by simpa using elsewhere
  rcases Bool.or_eq_true_iff.mp depends with free|direct
  · have no : Name.param (Port.site slot) ∉ codeSlots c.input := by simpa [localKey] using free
    rw [stable_call_pair s ρ slot raw c ⟨no,resultElsewhere⟩] at given
    rwa [stable_call_pair s ρ slot narrow c ⟨no,resultElsewhere⟩]
  · have ⟨a,b⟩ := Bool.and_eq_true_iff.mp direct
    have input := direct_input_has_same_pair slot c.input a b
    have pairVal (x : Computation) : callPair s (plug ρ slot x) c = (x,ρ (.site c.site)) := by
      unfold callPair
      rw [input]
      change (plug ρ slot x (.site slot),plug ρ slot x (.site c.site)) = _
      rw [plug_at,plug_else _ _ _ _ (fun same => resultElsewhere (Port.site.inj same))]
    rw [pairVal raw] at given
    rw [pairVal narrow]
    exact Transport.narrow_captured_call le given

theorem outward_ledger_weakens (s : Nat) (ρ : Port n → Computation) (slot : Nat)
    (outer : List (Call n)) (guards : outer.all (directOrAbsent slot) = true)
    {raw narrow f : Computation} (lower : Comp.le Common.model narrow raw)
    (got : Fits s (plug ρ slot raw) f outer) :
    Fits s (plug ρ slot narrow) f outer :=
  fun c mem => raw_port_controls_outward_call s ρ slot c ((List.all_eq_true.mp guards) c mem) lower (got c mem)

theorem actual_outward_closure_code_exact (s : Nat) (ρ : Port n → Computation)
    (slot : Nat) (f : Computation) (inner outer : List (Call n)) (body : Code n)
    (localGuard : noDemandMentions slot inner = true)
    (outGuard : outer.all (directOrAbsent slot) = true)
    (valid : Existing body.ty) (out : Computation) :
    (∃ x, Fits s (plug ρ slot x) x inner ∧ Fits s (plug ρ slot x) f outer ∧
      Comp.le Common.model (fnValue x (body.eval Common.model (decode s (plug ρ slot x))) rowEmpty) out)
    ↔ (∃ raw, Fits s (plug ρ slot raw) f outer ∧
      Comp.le Common.model ((correlatedArrow slot inner body).eval Common.model
        (decode s (plug ρ slot raw))) out) := by
  constructor
  · rintro ⟨x,ready,cap,result⟩
    refine ⟨x,cap,?_⟩
    rw [correlated_arrow_eval]
    have ⟨mutualValue,sameRow⟩ := clipping_existing_value_equiv s ρ slot inner x localGuard ready
    have paired := plug_both_equiv s ρ slot (clipped s ρ slot inner x) x mutualValue sameRow
    have sameBody := code_equiv _ _ paired.2 paired.1 body valid
    have rowsBack : Common.rowLe x.2 (clipped s ρ slot inner x).2 :=
      sameRow.symm ▸ Common.rowLe_refl _
    exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨⟨mutualValue.2,rowsBack⟩,sameBody.1,Common.rowLe_refl _⟩) result
  · rintro ⟨raw,cap,result⟩
    let narrow := clipped s ρ slot inner raw
    have smaller : Comp.le Common.model narrow raw := by
      change Comp.le Common.model (clipped s ρ slot inner raw) raw
      rw [clipped_eval s ρ slot inner localGuard]
      exact ⟨upper_left _ _,Common.rowLe_refl _⟩
    rw [correlated_arrow_eval] at result
    exact ⟨narrow,clipping_fits s ρ slot inner localGuard raw,
      outward_ledger_weakens s ρ slot outer outGuard smaller cap,result⟩

end Yulang.I146.C699.Local.Seed.Covariant
