import Yulang.BranchInputs
import Yulang.AssociatedOutputs

/-!
# Releasing arguments of a selected role (§6.3, §6.5)

Pending applications supply directed edges from each actual to its
domain. A selected key with no written expectation can discharge these
edges immediately. The same applies to the seed and step of a fold.
Ordinary parameters with a declared conversion target have already
been handled separately. This file assumes that classification.

The report is taken before solving the next wave of projections. The
comparison below uses all pending arguments, including curried stages.
Edges into top and self edges are redundant. The result concerns the
constraints of the probe and the associated values obtainable at its
solutions. It does not assert that a particular solver finds a solution.
-/
namespace Yulang.RoleArguments

open CommonNominalCarrier (Ty Subtype subtype_refl)
open SequenceSources (Edge Reached)
open UnifiedInference.QualifiedExecution.Outputs (select exact_selection)
open Roles (Goal Term AssocEnv RoleDecls AssocDerives assocValue)

def check (queued : List Edge) (tops : List Nat) (released : List Edge) :=
  BranchInputs.same released (queued.filter fun e => e.1 != e.2 && !tops.contains e.2)

def Holds (edges : List Edge) (σ : Nat → Ty) :=
  ∀ e ∈ edges, Subtype (σ e.1) (σ e.2)

def Tops (tops : List Nat) (σ : Nat → Ty) :=
  ∀ j ∈ tops, ∀ t, Subtype t (σ j)

variable {queued released : List Edge} {tops : List Nat}

theorem check_iff :
    check queued tops released = true ↔
    ∀ e, e ∈ released ↔ e ∈ queued ∧ e.1 ≠ e.2 ∧ e.2 ∉ tops := by
  simp [check, BranchInputs.same_iff, List.mem_filter]

theorem supply (ok : check queued tops released = true) {x y : Nat}
    (edge : (x, y) ∈ queued) (use : y ∉ tops)
    {roots : List Nat} {edges : List Edge} (source : Reached (edges ++ released) roots x) :
    Reached (edges ++ released) roots y := by
  by_cases eq : x = y
  · exact eq ▸ source
  exact .step source (List.mem_append_right _ ((check_iff.mp ok _).mpr ⟨edge, eq, use⟩))

theorem exact (ok : check queued tops released = true) (σ : Nat → Ty) (t : Tops tops σ) :
    Holds released σ ↔ Holds queued σ := by
  constructor
  · intro h e he
    by_cases same : e.1 = e.2
    · rw [same]
      exact subtype_refl _
    by_cases top : e.2 ∈ tops
    · exact t _ top _
    exact h e ((check_iff.mp ok _).mpr ⟨he, same, top⟩)
  · exact fun h e he => h e ((check_iff.mp ok _).mp he).1

theorem stages {a b ar br : List Edge} (first : check a tops ar = true)
    (next : check b tops br = true) : check (a ++ b) tops (ar ++ br) = true := by
  rw [check_iff]
  intro e
  rw [List.mem_append, List.mem_append, check_iff.mp first, check_iff.mp next]
  exact or_and_right.symm

/-- Any restrictions from the enclosing code, including the chosen
receiver and subsequent field use, are shared by both solutions. -/
theorem projection (ok : check queued tops released = true)
    (env : AssocEnv) (roles : RoleDecls)
    (wf : Roles.WellFormed env.cores) (valid : Roles.AssocWellFormed env roles)
    (goal : (Nat → Ty) → Goal) (rest : (Nat → Ty) → Prop) (name : Nat) (v : Term) :
    (∃ σ, Tops tops σ ∧ rest σ ∧ Holds released σ ∧
      Roles.resolve env.cores wf (goal σ) = .resolved ∧
      ∃ i, select env (goal σ) = some i ∧
        assocValue i (roles (goal σ).role) (goal σ) name = some v) ↔
    (∃ σ, Tops tops σ ∧ rest σ ∧ Holds queued σ ∧
      Roles.resolve env.cores wf (goal σ) = .resolved ∧
      AssocDerives env roles (goal σ) name v) := by
  constructor
  · rintro ⟨σ, t, r, hs, resolved, i, chosen, value⟩
    obtain ⟨j, found, _, _, derives, _⟩ := exact_selection env roles wf valid _ resolved
    have h := Option.some.inj (chosen.symm.trans found)
    subst j
    exact ⟨σ, t, r, (exact ok σ t).mp hs, resolved, (derives name v).mp value⟩
  · rintro ⟨σ, t, r, hs, resolved, proof⟩
    obtain ⟨i, chosen, _, _, derives, _⟩ := exact_selection env roles wf valid _ resolved
    exact ⟨σ, t, r, (exact ok σ t).mpr hs, resolved, i, chosen, (derives name v).mpr proof⟩

end Yulang.RoleArguments
