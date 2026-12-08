import Yulang.I146BooleanObligationsC700

/-! Reify one lexical Boolean demand in the root arrow without
altering the input row or splitting one formal into two valuations.
The declared result set is preserved in both directions. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C698.Shared.Assembly.Ground (Code external)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local.ClosedHigher.BooleanProbe (boolClamp clamp_boolean clamp_boolean_below admitted_boolean_below_clamp)
open Yulang.I146.C699.Local.ScalarLambda (formal binder initial_binder_safe inserted_mono_environment)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I145.C697.Clamp (code_equiv VE)
open Yulang.I145.C697.Surface (Existing checkTy check_exact)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

def clippedArg (needed : Bool) (x : Computation) : Computation :=
  if needed then boolClamp x else x

def root (ρ : Port n → Computation) (x : Computation) : Port n → Computation
  | .argument => x
  | j => ρ j

def clampedCode (needed : Bool) : Code n :=
  if needed then ⟨.inter (.var binder) (.base .bool),.var binder⟩ else formal

def assignment (needed : Bool) (name : Name (Port n)) : Code n :=
  if name = binder then clampedCode needed else .var name

def abstractPlan (p : Plan n) : Code n :=
  let d := clampedCode (n := n) p.bool
  let r := p.code.subst (assignment p.bool)
  .pure (.arrow d.ty d.row r.ty r.row)

@[simp] theorem root_argument (ρ : Port n → Computation) (x : Computation) :
    root ρ x .argument = x := rfl

theorem decode_root_else (s : Nat) (ρ : Port n → Computation) (x : Computation)
    (name : Name (Port n)) (no : name ≠ binder) : decode s (root ρ x) name = decode s ρ name := by
  cases name with
  | operation _ | visible _ => rfl
  | param p =>
    cases p <;> first | rfl | exact False.elim (no rfl)

theorem root_reset (ρ : Port n → Computation) : root ρ (ρ .argument) = ρ := by
  funext p
  cases p <;> rfl

theorem clipped_code_interp (needed : Bool) (s : Nat) (ρ : Port n → Computation) :
    valCode s ρ (clampedCode needed) = clippedArg needed (ρ .argument) := by
  cases needed <;> rfl

theorem assignment_eval (needed : Bool) (s : Nat) (ρ : Port n → Computation) (name : Name (Port n)) :
    valCode s ρ (assignment needed name) =
      decode s (root ρ (clippedArg needed (ρ .argument))) name := by
  by_cases h : name = binder
  · subst name
    unfold assignment
    simp only [ite_true]
    exact clipped_code_interp _ _ _
  · unfold assignment
    simp only [h,ite_false]
    rw [decode_root_else s ρ _ name h]
    rfl

theorem abstract_plan_interp (s : Nat) (ρ : Port n → Computation) (p : Plan n) :
    valCode s ρ (abstractPlan p) =
      fnValue (clippedArg p.bool (ρ .argument))
        (valCode s (root ρ (clippedArg p.bool (ρ .argument))) p.code) rowEmpty := by
  change fnValue (valCode s ρ (clampedCode p.bool))
    ((p.code.subst (assignment p.bool)).eval Common.model (decode s ρ)) rowEmpty = _
  rw [clipped_code_interp,CompTerm.eval_subst]
  congr 2
  funext j
  exact assignment_eval p.bool s ρ j

theorem clipping_ok (need : Bool) (ρ : Port n → Computation) :
    RootOK need (root ρ (clippedArg need (ρ .argument))) := by
  cases need with
  | false => intro h; cases h
  | true => intro _; exact clamp_boolean _

theorem admissible_clipping (need : Bool) (ρ : Port n → Computation) (h : RootOK need ρ) :
    (clippedArg need (ρ .argument)).2 = (ρ .argument).2 ∧
    VE (clippedArg need (ρ .argument)).1 (ρ .argument).1 := by
  cases need with
  | false => exact ⟨rfl,Common.subtype_refl _,Common.subtype_refl _⟩
  | true => exact ⟨rfl,(clamp_boolean_below _).1,(admitted_boolean_below_clamp _ (h rfl)).1⟩

theorem preserved_code_above (s : Nat) (ρ : Port n → Computation) (x y : Computation)
    (same : x.2 = y.2) (ve : VE x.1 y.1) (p : Code n) (good : Existing p.ty) :
    Comp.le Common.model (valCode s (root ρ x) p) (valCode s (root ρ y) p) := by
  have names (k : Name (Port n)) : VE (decode s (root ρ x) k).1 (decode s (root ρ y) k).1 := by
    by_cases h : k = binder
    · subst k; exact ve
    · rw [decode_root_else _ _ _ _ h,decode_root_else _ _ _ _ h]
      exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  have rows (k : Name (Port n)) :
      (decode s (root ρ x) k).2 = (decode s (root ρ y) k).2 := by
    by_cases h : k = binder
    · subst k; exact same
    · rw [decode_root_else _ _ _ _ h,decode_root_else _ _ _ _ h]
  exact (code_equiv _ _ rows names p good).1

def boolDraft (i : Input s) : Option (Draft n) := do
  match i.body with
  | .lam body =>
    let p ← gather i.declarations (formal :: i.context.map external) 0 body
    if checkTy p.code.ty then return ⟨[],abstractPlan p⟩ else none
  | _ => none

theorem verified_boolean_draft (i : Input s) (d : Draft n)
    (ran : boolDraft i = some d) (out : Computation) :
    Declarative i out ↔ ∃ ρ : Port n → Computation, Comp.le Common.model (valCode s ρ d.code) out := by
  unfold boolDraft at ran
  split at ran
  · rename_i t source
    simp only [bind,Option.bind_eq_some_iff] at ran
    obtain ⟨p,built,done⟩ := ran
    split at done
    · rename_i shape
      obtain rfl := Option.some.inj done.symm
      have good := (check_exact _).mp shape
      have body (ρ : Port n → Computation) (r : Computation) :=
        gather_exact i.declarations _ 0 t p (initial_binder_safe i) built ρ r
      change Typing (signatures i.declarations) (Yulang.I142.C677.declaredContext i) i.body.embed out ↔ _
      rw [source]
      change Typing _ _ (.lam t.embed) out ↔ _
      rw [Typing.lam_iff]
      constructor
      · rintro ⟨x,b,typed,above⟩
        let ρ : Port n → Computation := fun
          | .argument => x
          | _ => (.bottom,rowEmpty)
        have h := body ρ b
        rw [inserted_mono_environment] at h
        have ⟨valid,minimum⟩ := h.mp typed
        have ⟨r,eq⟩ := admissible_clipping p.bool ρ valid
        have smallerBody := preserved_code_above s ρ (clippedArg p.bool x) x r eq p.code good
        rw [show root ρ x = ρ from root_reset ρ] at smallerBody
        have arrow := (arrow_le _ _ _ _ rowEmpty rowEmpty).mpr
          ⟨(show Comp.le Common.model x (clippedArg p.bool x) from ⟨eq.2,r.symm ▸ Common.rowLe_refl _⟩),
            le_trans _ _ _ smallerBody minimum,Common.rowLe_refl _⟩
        refine ⟨ρ,?_⟩
        rw [abstract_plan_interp]
        exact le_trans _ _ _ arrow above
      · rintro ⟨ρ,h⟩
        rw [abstract_plan_interp] at h
        let x := clippedArg p.bool (ρ .argument)
        let next := root ρ x
        let b := valCode s next p.code
        have bodyAt := body next b
        rw [inserted_mono_environment] at bodyAt
        exact ⟨x,b,bodyAt.mpr ⟨clipping_ok _ _,comp_refl _⟩,h⟩
    · cases done
  · cases ran

end Yulang.I146.C700.BoolLedger
