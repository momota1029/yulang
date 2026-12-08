import Yulang.I146BooleanWalkExactC700

/-! Close an exact symbolic body rule once. The full walk and any
future passes share its source and readback contract. -/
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

theorem abstraction_of_exact_body (i : Input s) (t : Resolved s) (p : Plan n)
    (source : i.body = .lam t) (good : Existing p.code.ty)
    (body : ∀ (ρ : Port n → Computation), ExactModels i.declarations
      (formal :: i.context.map external) t p ρ) (out : Computation) :
    Declarative i out ↔ ∃ ρ, Comp.le Common.model (valCode s ρ (abstractPlan p)) out := by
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

def walkDraft (i : Input s) : Option (Draft n) := do
  match i.body with
  | .lam t =>
    let (p,_) ← walk i.declarations (formal :: i.context.map external) t 0
    if checkTy p.code.ty then return ⟨[],abstractPlan p⟩ else none
  | _ => none

theorem checked_walk_draft_models (i : Input s) (d : Draft n)
    (ran : walkDraft i = some d) (out : Computation) :
    Declarative i out ↔ ∃ ρ, Comp.le Common.model (valCode s ρ d.code) out := by
  unfold walkDraft at ran
  split at ran
  · rename_i t source
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨p,last,built,done⟩ := ran
    split at done
    · rename_i shape
      obtain rfl := Option.some.inj done.symm
      exact abstraction_of_exact_body i t p source ((check_exact _).mp shape)
        (walk_exact _ _ _ _ _ _ (initial_binder_safe i) built) out
    · cases done
  · cases ran

end Yulang.I146.C700.BoolLedger
