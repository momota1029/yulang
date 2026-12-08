import Yulang.I146CompoundGuardReadbackC702

/-! The finite Boolean ledger can be eliminated, not merely tested:
for every printable code, the narrowed code ranges over exactly the
result models of the original code with all recorded Bool predicates.
The result keeps immediate rows and all non-owner ports. -/
namespace Yulang.I146.C702.Guard

open Core.PresenceGeneration (Comp CompTerm RowTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I145.C697.Clamp (code_equiv VE)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

def Obeys (ss : List Nat) (ρ : Port n → Computation) : Prop :=
  ∀ i ∈ ss, Common.Subtype (ρ (.site i)).1 (.base .bool)

theorem decoded_rows_are_unmodified (ss : List Nat) (s : Nat) (ρ : Port n → Computation)
    (key : Name (Port n)) : (decode s (narrow ss ρ) key).2 = (decode s ρ key).2 := by
  cases key with
  | operation _ | visible _ => rfl
  | param p => exact narrow_preserves_the_row ss ρ p

theorem arbitrary_row_expression_is_unmodified (ss : List Nat) (s : Nat) (ρ : Port n → Computation)
    (row : RowTerm (Name (Port n))) :
    row.eval Common.model (decode s (narrow ss ρ)) = row.eval Common.model (decode s ρ) := by
  induction row with
  | empty => rfl
  | var k => exact decoded_rows_are_unmodified ss s ρ k
  | join a b A B =>
    change Common.rowJoin (a.eval Common.model (decode s (narrow ss ρ)))
      (b.eval Common.model (decode s (narrow ss ρ))) = _
    rw [A,B]
    rfl

theorem substituting_a_guard_ledger_leaves_the_whole_immediate_row
    (ss : List Nat) (s : Nat) (ρ : Port n → Computation) (code : Code n) :
    (valCode s ρ (code.subst (substitution ss))).2 = (valCode s ρ code).2 := by
  unfold valCode
  rw [simultaneous_narrowing_interprets_any_code]
  exact arbitrary_row_expression_is_unmodified ss s ρ code.row

theorem satisfying_valuations_keep_the_printable_code_mutually_included
    (ss : List Nat) (s : Nat) (ρ : Port n → Computation) (code : Code n)
    (visible : Existing code.ty) (fit : Obeys ss ρ) :
    Comp.le Common.model (valCode s ρ (code.subst (substitution ss))) (valCode s ρ code) ∧
      Comp.le Common.model (valCode s ρ code) (valCode s ρ (code.subst (substitution ss))) := by
  have vals (key : Name (Port n)) : VE (decode s (narrow ss ρ) key).1 (decode s ρ key).1 := by
    cases key with
    | operation d | visible d => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
    | param p =>
      obtain ⟨h,k⟩ := narrow_equivalent_on_satisfying_inputs ss ρ fit p
      exact ⟨h.1,k.1⟩
  have together := code_equiv (decode s (narrow ss ρ)) (decode s ρ)
    (decoded_rows_are_unmodified ss s ρ) vals code visible
  unfold valCode
  rw [simultaneous_narrowing_interprets_any_code]
  exact together

theorem boolean_elimination_is_exact_for_models_of_any_printable_code
    (ss : List Nat) (s : Nat) (code : Code n) (visible : Existing code.ty) (out : Computation) :
    (∃ ρ, Comp.le Common.model (valCode s ρ (code.subst (substitution ss))) out) ↔
      ∃ ρ, Obeys ss ρ ∧ Comp.le Common.model (valCode s ρ code) out := by
  constructor
  · rintro ⟨ρ,h⟩
    refine ⟨narrow ss ρ,narrow_establishes_every_obligation ss ρ,?_⟩
    unfold valCode at h ⊢
    rwa [simultaneous_narrowing_interprets_any_code] at h
  · rintro ⟨ρ,fit,h⟩
    exact ⟨ρ,le_trans _ _ _ (satisfying_valuations_keep_the_printable_code_mutually_included
      ss s ρ code visible fit).1 h⟩

theorem collected_compound_guard_eliminates_exactly_its_bool_upper_bound
    (b : Build n) (g : TyTerm (Name (Port n))) (ss : List Nat) (got : Compound.collect b g = some ss)
    (s : Nat) (code : Code n) (visible : Existing code.ty) (out : Computation) :
    (∃ ρ, Comp.le Common.model (valCode s ρ (code.subst (substitution ss))) out) ↔
      ∃ ρ, Common.Subtype (g.eval Common.model (decode s ρ)) (.base .bool) ∧
        Comp.le Common.model (valCode s ρ code) out := by
  refine (boolean_elimination_is_exact_for_models_of_any_printable_code ss s code visible out).trans ?_
  exact exists_congr fun ρ => and_congr
    (Compound.boolean_condition_iff_every_named_bound b g s ρ ss got).symm Iff.rfl

end Yulang.I146.C702.Guard
