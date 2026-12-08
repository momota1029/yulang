import Yulang.I146RelocationWalkScopeC701
import Yulang.I146RetainedCovariantClosureC701

/-! An executable sufficient polarity check for an argument code. It
uses no semantic witness: a computation may depend on the retained
root in positive data/result positions, but a moving arrow input is
never silently presumed covariant. -/
namespace Yulang.I146.C701.Covariant

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root decode_root_else)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots code_eval_agrees)
open Yulang.I145.C697.Arrow (arrow_le fnValue)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Common (rowEmpty rowLe rowLe_refl subtype_refl subtype_trans)

def fixedNames (xs : List (Name (Port n))) : Bool := !(xs.contains binder)

def covariantType : Value n → Bool
  | .var _ | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .pair a b | .union a b | .inter a b => covariantType a && covariantType b
  | .variant _ a => covariantType a
  | .arrow a ra b _ => fixedNames (typeSlots a ++ rowSlots ra) && covariantType b
  | x => fixedNames (typeSlots x)

theorem fixed_code_ignores_root (s : Nat) (ρ : Port n → Computation)
    (x y : Computation) (c : Code n) (fixed : fixedNames (codeSlots c) = true) :
    valCode s (root ρ x) c = valCode s (root ρ y) c := by
  have no : binder ∉ codeSlots c := by simpa [fixedNames] using fixed
  apply code_eval_agrees
  intro key seen
  have neq : key ≠ binder := fun eq => no (eq ▸ seen)
  rw [decode_root_else _ _ _ _ neq,decode_root_else _ _ _ _ neq]

theorem fixed_type_ignores_root (s : Nat) (ρ : Port n → Computation)
    (x y : Computation) (a : Value n) (fixed : fixedNames (typeSlots a) = true) :
    a.eval Common.model (decode s (root ρ x)) = a.eval Common.model (decode s (root ρ y)) := by
  have H : fixedNames (codeSlots (CompTerm.pure a)) = true := by simpa only [codeSlots,CompTerm.pure,rowSlots,List.append_nil] using fixed
  exact congrArg Prod.fst (fixed_code_ignores_root s ρ x y (.pure a) H)

theorem root_rows_monotone (s : Nat) (ρ : Port n → Computation) (x y : Computation)
    (order : Comp.le Common.model x y) (r : R n) :
    rowLe (r.eval Common.model (decode s (root ρ x))) (r.eval Common.model (decode s (root ρ y))) := by
  induction r with
  | empty => exact rowLe_refl _
  | var k =>
    by_cases eq : k = binder
    · subst k
      exact order.2
    · change rowLe (decode s (root ρ x) k).2 (decode s (root ρ y) k).2
      rw [decode_root_else _ _ _ _ eq,decode_root_else _ _ _ _ eq]
      exact rowLe_refl _
  | join a b il ir =>
    exact fun p hit => hit.elim (fun left => .inl (il p left)) (fun right => .inr (ir p right))

theorem positive_type_sound (s : Nat) (ρ : Port n → Computation) (x y : Computation)
    (order : Comp.le Common.model x y) (a : Value n) (pass : covariantType a = true) :
    Common.Subtype (a.eval Common.model (decode s (root ρ x))) (a.eval Common.model (decode s (root ρ y))) := by
  induction a with
  | var k =>
    by_cases eq : k = binder
    · subst k; exact order.1
    · change Common.Subtype (decode s (root ρ x) k).1 (decode s (root ρ y) k).1
      rw [decode_root_else _ _ _ _ eq,decode_root_else _ _ _ _ eq]
      exact subtype_refl _
  | base _ | bottom | top | emptyRecord | exactEmpty => exact subtype_refl _
  | pair a b il ir =>
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp pass
    exact (Common.common_pair_iff _ _ _ _).mpr ⟨il A,ir B⟩
  | variant tag a ih => exact (Common.common_variant_iff _ _ _).mpr (ih pass)
  | union a b il ir =>
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp pass
    exact Common.common_union_mono (il A) (ir B)
  | inter a b il ir =>
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp pass
    exact (inter_upper_iff _ _ _).mpr
      ⟨subtype_trans (upper_left _ _) (il A),subtype_trans (upper_right _ _) (ir B)⟩
  | arrow a ra b rb il ir =>
    obtain ⟨frozen,B⟩ := Bool.and_eq_true_iff.mp pass
    let domain : Code n := ⟨a,ra⟩
    have same := fixed_code_ignores_root s ρ x y domain frozen
    have domainUp : Comp.le Common.model (valCode s (root ρ y) domain) (valCode s (root ρ x) domain) :=
      same ▸ comp_refl _
    let ret : Code n := ⟨b,rb⟩
    have retUp : Comp.le Common.model (valCode s (root ρ x) ret) (valCode s (root ρ y) ret) :=
      ⟨ir B,root_rows_monotone s ρ x y order rb⟩
    exact ((arrow_le (valCode s (root ρ x) domain) (valCode s (root ρ x) ret)
      (valCode s (root ρ y) domain) (valCode s (root ρ y) ret) rowEmpty rowEmpty).mpr
      ⟨domainUp,retUp,rowLe_refl _⟩).1
  | _ =>
    have same := fixed_type_ignores_root s ρ x y _ pass
    exact same ▸ subtype_refl _

def codeArg (s : Nat) (ρ : Port n → Computation) (c : Code n) (h : covariantType c.ty = true) : ArgModel :=
  ⟨fun x => valCode s (root ρ x) c,fun order =>
    ⟨positive_type_sound s ρ _ _ order c.ty h,root_rows_monotone s ρ _ _ order c.row⟩⟩

theorem arrow_in_negative_root_position_not_approved :
    covariantType (n := 1) (.arrow (.var binder) .empty (.base .unit) .empty) = false := rfl

end Yulang.I146.C701.Covariant
