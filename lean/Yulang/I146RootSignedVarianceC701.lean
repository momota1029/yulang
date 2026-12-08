import Yulang.I146CompoundRootSourceLayerC701

/-! A polarity-aware generalization of the conservative fixed-input
test: two arrow-input crossings restore positivity. Row positions
are tracked independently, since an immediate argument row itself
has contravariant position in an arrow. -/
namespace Yulang.I146.C701.Signed

open Core.PresenceGeneration (Comp CompTerm TyTerm RowTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground (Code R)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C700.BoolLedger (root decode_root_else)
open Yulang.I146.C701.Covariant (fixedNames fixed_type_ignores_root fixed_code_ignores_root
  root_rows_monotone ArgModel)
open Yulang.I145.C696.Readback (typeSlots rowSlots)
open Yulang.I145.C697.Arrow (arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.I145.C697.Clamp (upper_left upper_right)
open Common (rowEmpty rowLe rowLe_refl subtype_refl subtype_trans)

def pick (positive : Bool) (x y : α) : α := if positive then x else y

theorem flip_pick (d : Bool) (x y : α) : pick (!d) x y = pick d y x := by cases d <;> rfl

def permittedRow (positive : Bool) (r : R n) : Bool :=
  positive || fixedNames (rowSlots r)

def permittedValue (positive : Bool) : Value n → Bool
  | .var k => positive || decide (k ≠ binder)
  | .base _ | .bottom | .top | .emptyRecord | .exactEmpty => true
  | .pair a b | .union a b | .inter a b => permittedValue positive a && permittedValue positive b
  | .variant _ a => permittedValue positive a
  | .arrow a ra b rb => (permittedValue (!positive) a && permittedRow (!positive) ra) &&
      (permittedValue positive b && permittedRow positive rb)
  | x => fixedNames (typeSlots x)

theorem read_row_in_order (s : Nat) (ρ : Port n → Computation) (d : Bool)
    {x y : Computation} (le : Comp.le Common.model x y) (c : R n) (ok : permittedRow d c = true) :
    rowLe (c.eval Common.model (decode s (root ρ (pick d x y))))
      (c.eval Common.model (decode s (root ρ (pick d y x)))) := by
  cases d with
  | true => exact root_rows_monotone s ρ x y le c
  | false =>
    have eq := fixed_code_ignores_root s ρ y x ⟨.top,c⟩ (show fixedNames (rowSlots c) = true from ok)
    have rows := congrArg Prod.snd eq
    change rowLe (c.eval Common.model (decode s (root ρ y))) (c.eval Common.model (decode s (root ρ x)))
    change c.eval Common.model (decode s (root ρ y)) = c.eval Common.model (decode s (root ρ x)) at rows
    rw [rows]; exact rowLe_refl _

theorem read_value_in_order (s : Nat) (ρ : Port n → Computation)
    {x y : Computation} (le : Comp.le Common.model x y) (t : Value n) (d : Bool)
    (okay : permittedValue d t = true) :
    Common.Subtype (t.eval Common.model (decode s (root ρ (pick d x y))))
      (t.eval Common.model (decode s (root ρ (pick d y x)))) := by
  induction t generalizing d with
  | var k =>
    cases d with
    | true =>
      by_cases yes : k = binder
      · subst k; exact le.1
      · change Common.Subtype (decode s (root ρ x) k).1 (decode s (root ρ y) k).1
        rw [decode_root_else _ _ _ _ yes,decode_root_else _ _ _ _ yes]
        exact subtype_refl _
    | false =>
      have neq : k ≠ binder := of_decide_eq_true okay
      change Common.Subtype (decode s (root ρ y) k).1 (decode s (root ρ x) k).1
      rw [decode_root_else _ _ _ _ neq,decode_root_else _ _ _ _ neq]
      exact subtype_refl _
  | base _ | bottom | top | emptyRecord | exactEmpty => exact subtype_refl _
  | pair l r il ir =>
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp okay
    exact (Common.common_pair_iff _ _ _ _).mpr ⟨il d L,ir d R⟩
  | union l r il ir =>
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp okay
    exact Common.common_union_mono (il d L) (ir d R)
  | inter l r il ir =>
    obtain ⟨L,R⟩ := Bool.and_eq_true_iff.mp okay
    exact (inter_upper_iff _ _ _).mpr
      ⟨subtype_trans (upper_left _ _) (il d L),subtype_trans (upper_right _ _) (ir d R)⟩
  | variant k a ih => exact (Common.common_variant_iff _ _ _).mpr (ih d okay)
  | arrow a ar b br il ir =>
    obtain ⟨⟨L,LR⟩,R,RR⟩ := Bool.and_eq_true_iff.mp
      (show ((permittedValue (!d) a && permittedRow (!d) ar) &&
          (permittedValue d b && permittedRow d br)) = true from okay) |>.imp
          (fun v => Bool.and_eq_true_iff.mp v) (fun v => Bool.and_eq_true_iff.mp v)
    let input : Code n := ⟨a,ar⟩
    let output : Code n := ⟨b,br⟩
    have domainOrder : Comp.le Common.model (valCode s (root ρ (pick (!d) x y)) input)
        (valCode s (root ρ (pick (!d) y x)) input) :=
      ⟨il (!d) L,read_row_in_order s ρ (!d) le ar LR⟩
    have rangeOrder : Comp.le Common.model (valCode s (root ρ (pick d x y)) output)
        (valCode s (root ρ (pick d y x)) output) :=
      ⟨ir d R,read_row_in_order s ρ d le br RR⟩
    rw [flip_pick,flip_pick] at domainOrder
    exact ((arrow_le (valCode s (root ρ (pick d x y)) input)
      (valCode s (root ρ (pick d x y)) output) (valCode s (root ρ (pick d y x)) input)
      (valCode s (root ρ (pick d y x)) output) rowEmpty rowEmpty).mpr
      ⟨domainOrder,rangeOrder,rowLe_refl _⟩).1
  | _ =>
    rw [fixed_type_ignores_root s ρ (pick d x y) (pick d y x) _ okay]
    exact subtype_refl _

def argumentModel (s : Nat) (ρ : Port n → Computation) (c : Code n)
    (approved : permittedValue true c.ty = true) : ArgModel :=
  ⟨fun x => valCode s (root ρ x) c,
    fun le => ⟨read_value_in_order s ρ le c.ty true approved,root_rows_monotone s ρ _ _ le c.row⟩⟩

def signedTest (c : Code n) : Bool := permittedValue true c.ty

def doubleArrow : Value 1 :=
  .arrow (.arrow (.var binder) (.var binder) (.base .unit) .empty) .empty (.base .unit) .empty

theorem double_negative_value_and_row_are_approved :
    Yulang.I146.C701.Covariant.covariantType doubleArrow = false ∧
      permittedValue true doubleArrow = true := ⟨rfl,rfl⟩

end Yulang.I146.C701.Signed
