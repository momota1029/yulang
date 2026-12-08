import Yulang.I146WideScalarExactC700

/-! Checked result handoff for ordinary roots and scalar lambdas.
The old deferred-control and approved callback paths retain priority. -/
namespace Yulang.I146.C700.Wide

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port)
open Yulang.I146.C698.Shared.Assembly.Ground (external)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local.ScalarLambda (formal initial_binder_safe)
open Yulang.I146.C699.Local.Lexical (normalizeInput normalized_declared_models)
open Yulang.I146.C700.BoolLedger (RootOK abstractPlan abstraction_of_exact_body)
open Yulang.I145.C697.Surface (checkTy check_exact)
open Yulang.I146.C700.ProductCapture (productDraft productDisplay)

def scalarDraft (gate : Gate n) (i : Input s) : Option (Draft n) := do
  match i.body with
  | .lam t =>
    let (p,_) ← walk gate i.declarations (formal :: i.context.map external) t 0
    if checkTy p.code.ty then return ⟨[],abstractPlan p⟩ else none
  | t =>
    let (p,_) ← walk gate i.declarations (i.context.map external) t 0
    if p.bool then none else return ⟨[],p.code⟩

theorem scalar_draft_exact (gate : Gate n) (proved : GateSound gate) (i : Input s) (d : Draft n)
    (ran : scalarDraft gate i = some d) (out : Computation) :
    Declarative i out ↔ ∃ ρ, Comp.le Common.model (valCode s ρ d.code) out := by
  unfold scalarDraft at ran
  split at ran
  · rename_i t authored
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨p,k,hit,done⟩ := ran
    split at done
    · rename_i allowed
      obtain rfl := Option.some.inj done.symm
      exact abstraction_of_exact_body i t p authored ((check_exact _).mp allowed)
        (walk_exact _ proved _ _ _ _ _ _ (initial_binder_safe i) hit) out
    · cases done
  · rename_i t authored
    simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨p,k,hit,done⟩ := ran
    split at done
    · cases done
    · rename_i ordinary
      obtain rfl := Option.some.inj done.symm
      have h (ρ : Port n → Computation) := walk_exact _ proved _ _ _ _ _ _ (initial_ground_name_bound i) hit ρ out
      have all (ρ : Port n → Computation) : Declarative i out ↔ Comp.le Common.model (valCode s ρ p.code) out := by
        have raw := h ρ
        rw [authored_context_exact] at raw
        change Typing _ _ i.body.embed out ↔ _
        have trivial : RootOK p.bool ρ := fun one => False.elim (ordinary one)
        exact raw.trans ⟨And.right,fun x => ⟨trivial,x⟩⟩
      exact ⟨fun h => ⟨fun _ => (.bottom,Common.rowEmpty),(all _).mp h⟩,fun ⟨v,h⟩ => (all v).mpr h⟩

def extendedDraft : Program s n → Option (Draft n)
  | .ground i => (productDraft (.ground i)).orElse (fun _ => scalarDraft structuralGate (normalizeInput i))
  | .family i => productDraft (.family (s := s) i)

def display (i : Program s n) : Option (Readback (Port n)) := do
  let d ← extendedDraft i
  checked d.allowed d.code

theorem keeps_previous_view (i : Program s n) (r : Readback (Port n))
    (old : productDisplay i = some r) : display i = some r := by
  unfold productDisplay at old
  simp only [bind,Option.bind_eq_some_iff] at old
  obtain ⟨d,ran,shown⟩ := old
  have copied : extendedDraft i = some d := by
    cases i with
    | ground x => simp [extendedDraft,ran]
    | family x => exact ran
  simp [display,copied,shown]

theorem selected_scalar_outcomes (i : Input s) (d : Draft n) (r : Readback (Port n))
    (old : productDraft (Program.ground (n := n) i) = none)
    (ran : scalarDraft structuralGate (normalizeInput i) = some d)
    (shown : checked d.allowed d.code = some r) :
    display (Program.ground (n := n) i) = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  refine ⟨by simp [display,extendedDraft,old,ran,shown],fun out => ?_⟩
  refine (normalized_declared_models i out).trans ((scalar_draft_exact _ structural_gate_sound _ _ ran _).trans ?_)
  have seen := (checked_contract _ _ _ shown).2.2
  exact ⟨fun ⟨ρ,h⟩ => ⟨ρ,(seen _ _ _).mpr h⟩,fun ⟨ρ,h⟩ => ⟨ρ,(seen _ _ _).mp h⟩⟩

open Yulang.I144.C690.Controls (unionFixture ordinaryFixture)

theorem historic_union_now_exact :
    ∃ r : Readback (Port 1), display (Program.ground (n := 1) unionFixture) = some r ∧
      ∀ out, Declarative unionFixture out ↔ ∃ ρ, r.Up 1 ρ out :=
  ⟨_,selected_scalar_outcomes unionFixture _ _ rfl rfl rfl⟩

theorem ordinary_union_control_still_selected :
    (display (Program.ground (n := 1) ordinaryFixture)).isSome := by decide +kernel

def unsupportedDomain : Input 1 := ⟨[],[⟨.arrow (.base .bool) .empty (.base .unit) .empty,[]⟩],
  .app (.var 0) (.lit .int)⟩

theorem oracle_does_not_equate_bool_and_int :
    display (Program.ground (n := 1) unsupportedDomain) = none := rfl

end Yulang.I146.C700.Wide
