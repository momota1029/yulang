import Yulang.I144StablePrivateSignatureC693

/-! A syntactic directional comparison checks a candidate extremal local
assignment. It is conservative; mixed or unrecognized variance does
not license dropping the universal arm obligation. -/
namespace Yulang.I144.C693.GenericFamily
open Core.PresenceGeneration (RowTerm TyTerm Comp)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C679.LetEta (pure)

def Direction (positive : Bool) (a b : Common.Ty) : Prop :=
  if positive then Common.Subtype a b else Common.Subtype b a

theorem direction_refl (p : Bool) (t : Common.Ty) : Direction p t t := by
  cases p <;> exact Common.subtype_refl _

def tests (high : α → Bool) (positive : Bool) : TyTerm α → Bool
  | .var x => decide (high x = positive)
  | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .union a b | .inter a b | .pair a b | .record _ a b => tests high positive a && tests high positive b
  | .variant _ a => tests high positive a
  | .required _ a => closedType a
  | .recordDefault _ a b => closedType a && closedType b
  | .arrow a _ b _ => tests high (!positive) a && tests high positive b

theorem rows_eval_same (t : RowTerm α) (ρ σ : α → Computation)
    (rows : ∀ x, (ρ x).2 = (σ x).2) : t.eval Common.model ρ = t.eval Common.model σ := by
  induction t with
  | var x => exact rows x
  | empty => rfl
  | join a b ha hb => simp only [RowTerm.eval,ha,hb]

theorem from_variance (t : TyTerm α) (high : α → Bool)
    (ρ σ : α → Computation) (types : ∀ x, Direction (high x) (ρ x).1 (σ x).1)
    (rows : ∀ x, (ρ x).2 = (σ x).2)
    (positive : Bool) (h : tests high positive t = true) :
    Direction positive (t.eval Common.model ρ) (t.eval Common.model σ) := by
  induction t generalizing positive with
  | var x =>
    have eq : high x = positive := of_decide_eq_true h
    exact eq ▸ types x
  | base | bottom | top | emptyRecord | exactEmpty => exact direction_refl _ _
  | union a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have l := ha positive x
    have r := hb positive y
    cases positive <;> exact Common.common_union_mono l r
  | inter a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have l := ha positive x
    have r := hb positive y
    cases positive <;> exact Common.common_inter_mono l r
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have l := ha positive x
    have r := hb positive y
    cases positive <;> exact (Common.common_pair_iff _ _ _ _).mpr ⟨l,r⟩
  | record tag a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have l := ha positive x
    have r := hb positive y
    cases positive <;> exact Common.common_record_mono _ l r
  | required tag a ha =>
    have same := closedType_eval a h ρ σ
    simp only [TyTerm.eval,same]
    exact direction_refl _ _
  | recordDefault tag a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    simp only [TyTerm.eval,closedType_eval a x ρ σ,closedType_eval b y ρ σ]
    exact direction_refl _ _
  | variant tag a ha =>
    have l := ha positive h
    cases positive <;> exact (Common.common_variant_iff _ _ _).mpr l
  | arrow a ar b br ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    have left := ha (!positive) x
    have right := hb positive y
    simp only [TyTerm.eval,rows_eval_same ar ρ σ rows,rows_eval_same br ρ σ rows]
    cases positive <;> exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
      ⟨left,Common.rowLe_refl _,right,Common.rowLe_refl _⟩

def extreme (flags : Fin m → Bool) (j : Fin m) : Common.Ty :=
  if flags j then .top else .bottom

def extendFlags (flags : Fin m → Bool) : Empty ⊕ Fin m → Bool := Sum.elim Empty.elim flags

theorem extremal_types (flags : Fin m → Bool) (locals : Fin m → Common.Ty) (x : Empty ⊕ Fin m) :
    Direction (extendFlags flags x) (localEnv Empty.elim locals x).1
      (localEnv Empty.elim (extreme flags) x).1 := by
  cases x with
  | inl a => exact a.elim
  | inr j =>
    cases h : flags j with
    | false => simpa [Direction,localEnv,extendFlags,extreme,h,Comp.pure] using
        CommonEffectTypeNormalisation.bottom_subtype (locals j)
    | true => simpa [Direction,localEnv,extendFlags,extreme,h,Comp.pure] using
        CommonEffectTypeNormalisation.subtype_top (locals j)

theorem locals_rows_equal (locals sample : Fin m → Common.Ty) (x : Empty ⊕ Fin m) :
    (localEnv Empty.elim locals x).2 = (localEnv Empty.elim sample x).2 := by
  cases x with
  | inl a => exact a.elim
  | inr _ => rfl

def Centre.tests (p : Centre n m) (flags : Fin m → Bool) (positive : Bool) : Bool :=
  match p with
  | .authored t => GenericFamily.tests (extendFlags flags) positive t
  | _ => true

theorem centre_extremal (p : Centre n m) (flags : Fin m → Bool) (positive : Bool)
    (h : p.tests flags positive = true) (v : Fin n → Common.Ty) (locals : Fin m → Common.Ty) :
    Direction positive (p.eval v locals) (p.eval v (extreme flags)) := by
  cases p with
  | fixed | parameter => exact direction_refl _ _
  | authored t => exact from_variance t _ _ _ (extremal_types flags locals) (locals_rows_equal _ _) positive h

end Yulang.I144.C693.GenericFamily
