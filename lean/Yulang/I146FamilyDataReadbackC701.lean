import Yulang.I146FamilyDataLedgerC701

namespace Yulang.I146.C701.FamilyData

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689 (SymbolicEntry.Input)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Scheme Typed)
open Yulang.I145.C696.Readback (codeSlots cleanCode cleanCode_eval code_eval_agrees)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C697.Emitter (Name Step centerName)
open Yulang.I145.C697.Emitter.FiniteAdapter (classify)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers liftName presentation)
open Yulang.I146.C700.ReadbackTotal (existing_rename_clean checked_total_given_surface)
open Yulang.I146.C700.Certified (centers_restored putCenters familyScheme family_generic_bridge)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Profile (dataFirst)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

theorem data_type_existing (e : Expr table) : Existing e.step.code.ty := by
  induction e with
  | lit b => exact .base b
  | emptyRecord => exact .empty
  | request op d h => exact .var _
  | pair l r il ir => exact .pair il ir
  | variant tag a ih => exact .variant _ ih

theorem existing_rename (t : TyTerm α) (f : α → β) (h : Existing t) :
    Existing (t.rename f) := by
  induction h with
  | var k => exact .var _
  | base b => exact .base _
  | top => exact .top
  | bottom => exact .bottom
  | empty => exact .empty
  | pair _ _ ha hb => exact .pair ha hb
  | union _ _ ha hb => exact .union ha hb
  | inter _ _ ha hb => exact .inter ha hb
  | record tag _ _ ha hb => exact .record tag ha hb
  | variant tag _ ia => exact .variant tag ia
  | arrow _ _ _ _ ha hb => exact .arrow _ _ ha hb

theorem lifted_name_not_visible (key : Yulang.I145.C697.Heads.Names
    (Yulang.I145.C697.Emitter.FiniteAdapter.Rigid n) k) (d : Nat) :
    liftName key ≠ Yulang.I146.C698.Shared.Name.visible d := by
  cases key with
  | operation j => intro h; cases h
  | parameter p =>
    cases p with
    | inl x => cases x <;> (intro h; cases h)
    | inr x => intro h; cases h

theorem public_family_data_checked (e : Expr table) :
    ∃ r, checked [] (familyDraft e).code = some r := by
  have good : Existing (familyDraft e).code.ty := by
    have names := existing_rename _ (classify 0) (data_type_existing e)
    exact existing_rename_clean _ liftName names
  apply checked_total_given_surface [] _ good
  intro key h
  change Yulang.I146.C698.Shared.Name.visible key ∈ codeSlots ((after e).body.rename liftName) at h
  rw [rename_code_slots] at h
  obtain ⟨prior,_,eq⟩ := List.mem_map.mp h
  exact False.elim (lifted_name_not_visible prior key eq)

theorem public_data_preserves_shared_centers (e : Expr table) (v : Fin n → Common.Ty)
    (ρ : Port n → Computation) (same : Centers v ρ) :
    (familyDraft e).code.eval Common.model (decode 1 ρ) = e.model v := by
  change ((cleanCode (e.step.code.rename (classify 0))).rename liftName).eval Common.model (decode 1 ρ) = _
  rw [CompTerm.eval_rename,cleanCode_eval,CompTerm.eval_rename]
  rw [← named_eval_is_model e v (fun _ => (.bottom,Common.rowEmpty))]
  apply code_eval_agrees
  intro key mem
  cases key with
  | operation j => rfl
  | parameter a =>
    cases a with
    | center k => exact same k
    | localSlot j => exact False.elim (no_free_slot e _ mem)

theorem family_data_is_an_actual_checked_scheme (e : Expr table) : FamilyExact e.input := by
  obtain ⟨r,found⟩ := public_family_data_checked e
  have gate : checked (familyDraft e).allowed (familyDraft e).code = some r := found
  have read := (checked_contract _ _ _ gate).2.2
  refine ⟨r,?_,fun v out => ?_⟩
  · change (Yulang.I146.C698.Shared.Assembly.selectedDraft table e.ast).bind
      (fun d => checked d.allowed d.code) = some r
    rw [actual_public_draft]
    exact gate
  · refine (independent_family_data_models e v out).trans ?_
    constructor
    · intro upper
      let ρ := putCenters v (fun _ => (.bottom,Common.rowEmpty))
      have centers := centers_restored v (fun _ : Port n => (.bottom,Common.rowEmpty))
      exact ⟨ρ,centers,(read 1 ρ out).mpr ((public_data_preserves_shared_centers e v ρ centers).symm ▸ upper)⟩
    · rintro ⟨ρ,centers,model⟩
      have converted := (read 1 ρ out).mp model
      rwa [public_data_preserves_shared_centers e v ρ centers] at converted

theorem family_data_principal (e : Expr table) :
    ∃ (r : Readback (Port n)) (scheme : Scheme (Program.family (s := 1) e.input)),
      dataFirst (.family (s := 1) e.input) = some r ∧
      scheme.Params = (Port n → Computation) ∧
      ∀ v out, Typed (.family (s := 1) e.input) v out ↔ scheme.Up v out :=
  family_generic_bridge _ (family_data_is_an_actual_checked_scheme e)

end Yulang.I146.C701.FamilyData
