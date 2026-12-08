import Yulang.I146ActualResidualCompositionC700

/-! Public scheme parameters are free ports only. Family centres
are restored from the actual caller valuation, never supplied by
the source program as witnesses or chosen by the checker. -/
namespace Yulang.I146.C700.Certified

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Typed Scheme)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers explicitStop comparison port_quantifiers auto_callback_checked
  auditedDisplay only_stop_actual_deferred_assembly)
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I143.C679.LetEta (comp_refl)

def putCenters (v : Fin n → Common.Ty) (raw : Port n → Computation) : Port n → Computation
  | .center k => (v k,Common.rowEmpty)
  | x => raw x

theorem centers_restored (v : Fin n → Common.Ty) (raw : Port n → Computation) :
    Centers v (putCenters v raw) := fun _ => rfl

theorem restores_only_centers (v : Fin n → Common.Ty) (raw : Port n → Computation) (h : Centers v raw) :
    putCenters v raw = raw := by
  funext p
  cases p with
  | center i => exact (h i).symm
  | _ => rfl

def familyScheme (i : SymbolicEntry.Input n) (r : Readback (Port n))
    (meaning : ∀ v out, Typed (Program.family (s := 1) i) v out ↔
      ∃ env, Centers v env ∧ r.Up 1 env out) : Scheme (Program.family (s := 1) i) where
  form := .packed
  Params := Port n → Computation
  instantiate := fun v free => modelOf r 1 (putCenters v free)
  sound := fun v free => (meaning v _).mpr
    ⟨putCenters v free,centers_restored _ _,comp_refl _⟩

theorem family_scheme_exact (i : SymbolicEntry.Input n) (r : Readback (Port n))
    (meaning : ∀ v out, Typed (Program.family (s := 1) i) v out ↔
      ∃ env, Centers v env ∧ r.Up 1 env out)
    (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) i) v out ↔ (familyScheme i r meaning).Up v out := by
  refine (meaning v out).trans ?_
  constructor
  · rintro ⟨env,same,read⟩
    refine ⟨env,?_⟩
    change r.Up 1 (putCenters v env) out
    rwa [restores_only_centers v env same]
  · rintro ⟨env,h⟩
    exact ⟨putCenters v env,centers_restored v env,h⟩

theorem family_generic_bridge (i : SymbolicEntry.Input n)
    (seen : Yulang.I146.C700.Conformance.FamilyExact i) :
    ∃ (r : Readback (Port n)) (a : Scheme (Program.family (s := 1) i)),
      dataFirst (.family (s := 1) i) = some r ∧
      a.Params = (Port n → Computation) ∧
      ∀ v out, Typed (Program.family (s := 1) i) v out ↔ a.Up v out := by
  obtain ⟨r,found,meaning⟩ := seen
  exact ⟨r,familyScheme i r meaning,found,rfl,family_scheme_exact i r meaning⟩

theorem explicit_callback_centers_can_be_restored :
    Yulang.I146.C700.Conformance.FamilyExact explicitStop := by
  obtain ⟨receipt,r,_,_,shown,older⟩ := only_stop_actual_deferred_assembly
  have passed : checked [71] comparison = some r := shown
  have lens := (checked_contract _ _ r passed).2.2
  refine ⟨r,shown,fun v out => ?_⟩
  have exactBefore := (C690.Rejection.deferred_models receipt.before v out).symm.trans (older v out).1
  refine exactBefore.trans ?_
  constructor
  · rintro ⟨env,truth⟩
    have represented := (lens 1 env out).mp truth
    have reads (ρ : Port 1 → Computation) :=
      saturated_code_eval [71] (.pure (.base .unit)) (.site 0 : Port 1) .tail .unit 1 ρ
    change Comp.le Common.model
      ((saturatedCode [71] (.pure (.base .unit)) (Port.site (n := 1) 0) .tail .unit).eval Common.model (decode 1 env))
      out at represented
    rw [reads env] at represented
    refine ⟨putCenters v env,centers_restored _ _,(lens 1 _ _).mpr ?_⟩
    change Comp.le Common.model
      ((saturatedCode [71] (.pure (.base .unit)) (Port.site (n := 1) 0) .tail .unit).eval Common.model
        (decode 1 (putCenters v env))) out
    rw [reads (putCenters v env)]
    exact represented
  · rintro ⟨env,_,h⟩
    exact ⟨env,h⟩

theorem actual_annotated_family_has_centered_scheme :
    ∃ (r : Readback (Port 1)) (a : Scheme (Program.family (s := 1) explicitStop)),
      dataFirst (.family (s := 1) explicitStop) = some r ∧
      a.Params = (Port 1 → Computation) ∧
      ∀ v out, Typed (Program.family (s := 1) explicitStop) v out ↔ a.Up v out :=
  family_generic_bridge explicitStop explicit_callback_centers_can_be_restored

end Yulang.I146.C700.Certified
