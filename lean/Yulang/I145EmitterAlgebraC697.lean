import Yulang.I145EmitterReceiptC697

/-! Correctness of the executable local normalization/guard steps used by
the emitter. These are unconditional source-independent facts in Common;
no unverified syntactic equality is confused with a solver decision. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Clamp (VE inter_mono upper_left upper_right)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top bottom_subtype)
open Yulang.CommonEffectUniversalArms (union_le_iff)

theorem eqRow_sound [DecidableEq α] (a b : RowTerm α) (h : eqRow a b = true) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [eqRow]
  case join.join x y ihx ihy u v => exact ⟨ihx _ h.1,ihy _ h.2⟩

theorem eqTy_sound [DecidableEq α] (a b : TyTerm α) (h : eqTy a b = true) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [eqTy,sameBase]
  case union.union x y ihx ihy u v => exact ⟨ihx _ h.1,ihy _ h.2⟩
  case inter.inter x y ihx ihy u v => exact ⟨ihx _ h.1,ihy _ h.2⟩
  case pair.pair x y ihx ihy u v => exact ⟨ihx _ h.1,ihy _ h.2⟩
  case required.required i x ihx j u => exact ihx _ h.2
  case recordDefault.recordDefault i x y ihx ihy j u v => exact ⟨ihx _ h.1.2,ihy _ h.2⟩
  case record.record i x y ihx ihy j u v => exact ⟨ihx _ h.1.2,ihy _ h.2⟩
  case variant.variant i x ihx j u => exact ihx _ h.2
  case arrow.arrow x r y s ihx ihy u t v q =>
    exact ⟨ihx _ h.1.1.1,eqRow_sound _ _ h.1.1.2,ihy _ h.1.2,eqRow_sound _ _ h.2⟩

theorem join_empty_left (a : Common.Row) : Common.rowJoin Common.rowEmpty a = a := by
  funext p
  exact propext ⟨fun q => q.elim False.elim id,Or.inr⟩

theorem join_empty_right (a : Common.Row) : Common.rowJoin a Common.rowEmpty = a := by
  funext p
  exact propext ⟨fun q => q.elim id False.elim,Or.inl⟩

theorem join_idem (a : Common.Row) : Common.rowJoin a a = a := by
  funext p
  exact propext ⟨fun q => q.elim id id,Or.inl⟩

theorem join_eq_if (a b : Row n) (ρ : Name n → Computation) :
    (if eqRow a b then a else .join a b).eval Common.model ρ =
      Common.rowJoin (a.eval Common.model ρ) (b.eval Common.model ρ) := by
  split
  · rename_i h
    obtain rfl := eqRow_sound a b h
    exact (join_idem _).symm
  · rfl

theorem eval_join (a b : Row n) (ρ : Name n → Computation) :
    (join a b).eval Common.model ρ = Common.rowJoin (a.eval Common.model ρ) (b.eval Common.model ρ) := by
  cases a <;> cases b
  all_goals first
    | exact (join_empty_left _).symm
    | exact (join_empty_right _).symm
    | exact join_eq_if _ _ _

theorem eval_merge (a b : Ty n) (ρ : Name n → Computation) :
    VE ((merge a b).eval Common.model ρ) ((TyTerm.union a b).eval Common.model ρ) := by
  unfold merge
  split
  · rename_i eq
    obtain rfl := eqTy_sound a b eq
    let v : Common.Ty := a.eval Common.model ρ
    change VE v (.union v v)
    exact ⟨(union_le_iff v v (.union v v)).mp (Common.subtype_refl _)|>.1,
      (union_le_iff _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩⟩
  · exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

theorem meet_top_left (v : Common.Ty) : VE v (.inter .top v) :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨subtype_top _,Common.subtype_refl _⟩,upper_right _ _⟩

theorem meet_top_right (v : Common.Ty) : VE v (.inter v .top) :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,subtype_top _⟩,upper_left _ _⟩

theorem meet_eq_if (a b : Ty n) (ρ : Name n → Computation) :
    VE ((if eqTy a b then a else .inter a b).eval Common.model ρ)
      ((TyTerm.inter a b).eval Common.model ρ) := by
  split
  · rename_i eq
    obtain rfl := eqTy_sound a b eq
    let v : Common.Ty := a.eval Common.model ρ
    change VE v (.inter v v)
    exact ⟨(inter_upper_iff _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩,upper_left _ _⟩
  · exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

theorem eval_meet (a b : Ty n) (ρ : Name n → Computation) :
    VE ((meet a b).eval Common.model ρ) ((TyTerm.inter a b).eval Common.model ρ) := by
  cases a <;> cases b
  all_goals first
    | exact meet_top_left _
    | exact meet_top_right _
    | exact meet_eq_if _ _ _

def Need.Holds (γ : Name n → Computation) : Need n → Prop
  | .val a b => Common.Subtype (a.eval Common.model γ) (b.eval Common.model γ)
  | .eff a b => Common.rowLe (a.eval Common.model γ) (b.eval Common.model γ)

theorem cheap_guard_sound (γ : Name n → Computation) (need : Need n) (yes : need.trivial = true) :
    need.Holds γ := by
  cases need with
  | val a b =>
    simp only [Need.trivial] at yes
    split at yes
    · exact bottom_subtype _
    · exact subtype_top _
    · exact Common.exactEmpty_below_width
    · obtain rfl := eqTy_sound _ _ yes
      exact Common.subtype_refl _
  | eff a b =>
    simp only [Need.trivial] at yes
    split at yes
    · exact Common.rowEmpty_le _
    · obtain rfl := eqRow_sound _ _ yes
      exact Common.rowLe_refl _

end Yulang.I145.C697.Emitter
