import Yulang.I146WideBoundaryControlsC700

/-! Sufficient public readback condition independent of inference:
normalization and numbering preserve the available syntax, and
cleaned names have exactly the original visibility requirements. -/
namespace Yulang.I146.C700.ReadbackTotal

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I146.C698.Shared
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots cleanCode cleanRow cleanTy numbered number traversalNames
  joinWithoutEmpty)
open Yulang.I145.C697.Surface (checkTy check_exact Existing)

theorem without_empty_slots (x y : RowTerm α) :
    rowSlots (joinWithoutEmpty x y) = rowSlots x ++ rowSlots y := by
  cases x <;> cases y <;> simp [joinWithoutEmpty,rowSlots]

theorem clean_row_slots (r : RowTerm α) : rowSlots (cleanRow r) = rowSlots r := by
  induction r with
  | empty | var _ => rfl
  | join a b P Q => rw [cleanRow,without_empty_slots,P,Q]; rfl

theorem clean_type_slots (t : TyTerm α) : typeSlots (cleanTy t) = typeSlots t := by
  induction t <;> simp_all only [cleanTy,typeSlots,clean_row_slots]

theorem clean_code_slots (c : CompTerm α) : codeSlots (cleanCode c) = codeSlots c := by
  unfold cleanCode codeSlots
  rw [clean_type_slots,clean_row_slots]

theorem existing_rename_clean (t : TyTerm α) (name : α → β) (h : Existing t) :
    Existing ((cleanTy t).rename name) := by
  induction h with
  | var k => exact .var (name k)
  | base b => exact .base b
  | bottom => exact .bottom
  | top => exact .top
  | empty => exact .empty
  | union _ _ l r => exact .union l r
  | inter _ _ l r => exact .inter l r
  | pair _ _ l r => exact .pair l r
  | record t _ _ l r => exact .record t l r
  | variant t _ l => exact .variant t l
  | arrow _ _ _ _ l r => exact .arrow _ _ l r

theorem no_gate_loss_from_numbering [BEq α] (code : CompTerm α) (valid : Existing code.ty) :
    ∃ r, Yulang.I145.C697.Surface.checked code = some r := by
  have h : Existing (numbered (cleanCode code)).ty :=
    existing_rename_clean code.ty (number (cleanCode code)) valid
  unfold Yulang.I145.C697.Surface.checked
  rw [dite_eq_left ((check_exact _).mpr h)]
  exact ⟨_,rfl⟩

theorem checked_total_given_surface [DecidableEq α] (keys : List Nat) (code : CompTerm (Name α))
    (valid : Existing code.ty)
    (allow : ∀ key, .visible key ∈ codeSlots code → key ∈ keys) :
    ∃ r, checked keys code = some r := by
  obtain ⟨c,now⟩ := no_gate_loss_from_numbering code valid
  have all : (traversalNames (cleanCode code)).all (permitted keys) = true := by
    apply List.all_eq_true.mpr
    intro k mem
    cases k with
    | param _ | operation _ => rfl
    | visible d =>
      have appears : .visible d ∈ codeSlots code := by
        rw [← clean_code_slots code]
        exact List.mem_eraseDups.mp mem
      exact List.contains_iff_mem.mpr (allow d appears)
  have h : checked keys code = some ⟨code,c,traversalNames (cleanCode code)⟩ := by
    simp [checked,now,all]
  exact ⟨_,h⟩

end Yulang.I146.C700.ReadbackTotal
