import Yulang.I146SectionThreeExactC699

/-! One parametric scalar abstraction rule fills the zero-call case
without specific recognition of one, const or id. Run the ordinary
scalar compiler in the enlarged lexical context. Its established
all-model result is used with the same formal valuation under the arrow. -/
namespace Yulang.I146.C699.Local.ScalarLambda

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C698.Shared.Assembly.Ground (Code compile external)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local.Lexical (normalizeInput normalized_declared_models)
open Yulang.I146.C699.Local.Seed.Covariant (covariantDraft covariantDisplay)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty)

def binder : Name (Port n) := .param .argument

def formal : Code n := .var binder

def abstract (body : Code n) : Code n := .pure (.arrow (.var binder) (.var binder) body.ty body.row)

def abstractionDraft (i : Input s) : Option (Draft n) := do
  match i.body with
  | .lam body =>
    let (c,_) ← compile i.declarations (formal :: i.context.map external) body 0
    return ⟨[],abstract c⟩
  | _ => none

theorem inserted_mono_environment (i : Input s) (γ : Port n → Computation) :
    arity s γ (formal :: i.context.map external) =
      .mono (γ .argument) :: Yulang.I142.C677.declaredContext i := by
  change .mono (γ .argument) :: arity s γ (i.context.map external) = _
  rw [authored_context_exact]

theorem initial_binder_safe (i : Input s) : Env 0 (formal (n := n) :: i.context.map external) :=
  env_cons ⟨safe_var _ _ trivial,safe_var _ _ trivial⟩ (initial_ground_name_bound i)

theorem abstraction_draft_is_exact (i : Input s) (d : Draft n)
    (ran : abstractionDraft i = some d) (out : Computation) :
    Declarative i out ↔ ∃ γ : Port n → Computation, Comp.le Common.model (valCode s γ d.code) out := by
  unfold abstractionDraft at ran
  split at ran
  · rename_i body shape
    simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨bodyCode,last,observed,rfl⟩ := ran
    have exactBody (γ : Port n → Computation) (b : Computation) :=
      successful_ground_walk_all_models i.declarations body _ 0 last bodyCode
        (initial_binder_safe i) observed γ b
    change Typing (signatures i.declarations) (Yulang.I142.C677.declaredContext i) i.body.embed out ↔ _
    rw [shape]
    change Typing _ _ (.lam body.embed) out ↔ _
    rw [Typing.lam_iff]
    constructor
    · rintro ⟨input,bodyResult,typed,upper⟩
      let γ : Port n → Computation
        | .argument => input
        | _ => (.bottom,rowEmpty)
      have exactAt := exactBody γ bodyResult
      rw [inserted_mono_environment] at exactAt
      have bound := exactAt.mp typed
      change Comp.le Common.model (fnValue input bodyResult rowEmpty) out at upper
      refine ⟨γ,?_⟩
      change Comp.le Common.model (fnValue input (valCode s γ bodyCode) rowEmpty) out
      exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,bound,Common.rowLe_refl _⟩) upper
    · rintro ⟨γ,answer⟩
      have exactAt := exactBody γ (valCode s γ bodyCode)
      rw [inserted_mono_environment] at exactAt
      exact ⟨γ .argument,valCode s γ bodyCode,exactAt.mpr (comp_refl _),answer⟩
  · cases ran

def withScalarAbstraction : Program s n → Option (Draft n)
  | .ground i => (covariantDraft (.ground i)).orElse (fun _ => abstractionDraft (normalizeInput i))
  | .family i => covariantDraft (.family (s := s) i)

def display (i : Program s n) : Option (Readback (Port n)) := do
  let d ← withScalarAbstraction i
  checked d.allowed d.code

theorem preserves_selected (i : Program s n) (rd : Readback (Port n))
    (h : covariantDisplay i = some rd) : display i = some rd := by
  unfold covariantDisplay at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨d,ran,visible⟩ := h
  have preserved : withScalarAbstraction i = some d := by
    cases i with
    | ground m => simp [withScalarAbstraction,ran]
    | family f => exact ran
  simp [display,preserved,visible]

theorem checked_scalar_abstraction_exact (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (already : covariantDraft (Program.ground (n := n) i) = none)
    (ran : abstractionDraft (normalizeInput i) = some d)
    (pass : checked d.allowed d.code = some rd) :
    display (Program.ground (n := n) i) = some rd ∧
      ∀ out, Declarative i out ↔ ∃ γ : Port n → Computation, rd.Up s γ out := by
  refine ⟨by simp [display,withScalarAbstraction,already,ran,pass],fun out => ?_⟩
  refine (normalized_declared_models i out).trans ((abstraction_draft_is_exact _ _ ran _).trans ?_)
  have checkedMeaning := (checked_contract _ _ _ pass).2.2
  exact ⟨fun ⟨γ,h⟩ => ⟨γ,(checkedMeaning _ _ _).mpr h⟩,fun ⟨γ,h⟩ => ⟨γ,(checkedMeaning _ _ _).mp h⟩⟩

end Yulang.I146.C699.Local.ScalarLambda
