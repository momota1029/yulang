import Yulang.I145FrameApplicationC697

/-! Solve one isolated value interval without guessing a type or treating
bounds as public constraints. The non-emptiness obligation stays in the
surrounding internal ledger; it is not silently dropped. -/
namespace Yulang.I145.C697.Interval

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Clamp (Le VE inter_mono upper_left upper_right code_equiv)
open Yulang.I145.C697.Surface (Existing)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.I145.C696.Readback (cleanCode cleanCode_eval)
open Yulang.I144.C690.FamilySemantics (le_trans)

def clampTy (lower upper seed : Common.Ty) : Common.Ty := .inter (.union lower seed) upper

theorem union_lower_first (a b : Common.Ty) : Common.Subtype a (.union a b) :=
  ((union_le_iff _ _ _).mp (Common.subtype_refl _)).1

theorem clamp_is_model (lower upper seed : Common.Ty) (assum : Common.Subtype lower upper) :
    Common.Subtype lower (clampTy lower upper seed) ∧ Common.Subtype (clampTy lower upper seed) upper :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨union_lower_first _ _,assum⟩,upper_right _ _⟩

theorem reflects_fixed (lower upper v : Common.Ty)
    (lo : Common.Subtype lower v) (hi : Common.Subtype v upper) :
    VE (clampTy lower upper v) v :=
  ⟨Common.subtype_trans (upper_left _ _) ((union_le_iff _ _ _).mpr ⟨lo,Common.subtype_refl _⟩),
    (inter_upper_iff _ _ _).mpr ⟨((union_le_iff _ _ _).mp (Common.subtype_refl _)).2,hi⟩⟩

def subst (lo hi : TyTerm α) : Option α → CompTerm (Option α)
  | none => ⟨.inter (.union (lo.rename some) (.var none)) (hi.rename some),.var none⟩
  | some x => .var (some x)

def emitted (lo hi : TyTerm α) (inner : CompTerm (Option α)) : CompTerm (Option α) :=
  cleanCode (inner.subst (subst lo hi))

def clipped (lo hi : TyTerm α) (ρ : α → Computation) (seed : Computation) : Computation :=
  (clampTy (lo.eval Common.model ρ) (hi.eval Common.model ρ) seed.1,seed.2)

theorem code_instantiates (lo hi : TyTerm α) (code : CompTerm (Option α))
    (ρ : α → Computation) (free : Computation) :
    (emitted lo hi code).eval Common.model (extend ρ free) =
      code.eval Common.model (extend ρ (clipped lo hi ρ free)) := by
  rw [emitted,cleanCode_eval,CompTerm.eval_subst]
  congr 1
  funext i
  cases i with
  | some i => rfl
  | none =>
    simp only [subst,CompTerm.eval,TyTerm.eval,TyTerm.eval_rename,extend_comp_some,
      extend_none,RowTerm.eval]
    rfl

theorem interval_models (lo hi : TyTerm α) (code : CompTerm (Option α)) (vis : Existing code.ty)
    (ρ : α → Computation) (out : Computation) :
    (∃ t : Computation, Common.Subtype (lo.eval Common.model ρ) t.1 ∧
      Common.Subtype t.1 (hi.eval Common.model ρ) ∧
      Le (code.eval Common.model (extend ρ t)) out) ↔
    (Common.Subtype (lo.eval Common.model ρ) (hi.eval Common.model ρ) ∧
      ∃ free : Computation, Le ((emitted lo hi code).eval Common.model (extend ρ free)) out) := by
  constructor
  · rintro ⟨t,left,right,typed⟩
    refine ⟨Common.subtype_trans left right,t,?_⟩
    rw [code_instantiates]
    have h := reflects_fixed _ _ _ left right
    have eq := code_equiv (extend ρ (clipped lo hi ρ t)) (extend ρ t)
      (fun i => by cases i <;> rfl)
      (fun i => by cases i; exact h; exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩)
      code vis
    exact le_trans _ _ _ eq.1 typed
  · rintro ⟨compatible,t,typed⟩
    rw [code_instantiates] at typed
    have okay := clamp_is_model _ _ t.1 compatible
    exact ⟨clipped lo hi ρ t,okay.1,okay.2,typed⟩

end Yulang.I145.C697.Interval
