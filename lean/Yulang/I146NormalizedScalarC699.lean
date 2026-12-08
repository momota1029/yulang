import Yulang.I146NormalizedGroundReadbackC699

/-! The generic scalar-ground all-model theorem also applies after the
source-exact erasure. This deliberately promises only successful scalar
execution, not coverage or soundness for the unproved higher-order arm. -/
namespace Yulang.I146.C699.Local.Lexical

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port)
open Yulang.I146.C698.Shared.Assembly.Ground (draft)
open Yulang.I146.C699.Local.GroundScope (authored_ground_draft_exact)

theorem normalized_scalar_checked_exact (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (ran : draft (normalizeInput i) = some d)
    (published : checked d.allowed d.code = some rd) :
    normalizedDisplay (Program.ground (n := n) i) = some rd ∧
      ∀ ρ out, Declarative i out ↔ rd.Up s ρ out := by
  refine ⟨?_,?_⟩
  · simp [normalizedDisplay,normalizedDraft,Monomorphic.restrictedDraft,ran,published]
  · intro ρ out
    exact (normalized_declared_models i out).trans
      ((authored_ground_draft_exact (normalizeInput i) d ran ρ out).trans
        (((checked_contract _ _ _ published).2.2 s ρ out).symm))

theorem normalized_scalar_checked_principal (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (ran : draft (normalizeInput i) = some d)
    (shown : checked d.allowed d.code = some rd) :
    ∀ out, Declarative i out ↔ ∃ ρ, rd.Up s ρ out := by
  intro out
  have exactAt := (normalized_scalar_checked_exact i d rd ran shown).2
  exact ⟨fun h => ⟨fun _ => (.bottom,Common.rowEmpty),(exactAt _ out).mp h⟩,
    fun ⟨ρ,h⟩ => (exactAt ρ out).mpr h⟩

end Yulang.I146.C699.Local.Lexical
