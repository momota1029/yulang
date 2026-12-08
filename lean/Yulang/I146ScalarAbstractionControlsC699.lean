import Yulang.I146ScalarAbstractionC699
import Yulang.I145FragmentControlsC696

/-! No callable formal is needed for one, a scalar record lookup,
a literal branch with projections, or a polymorphic identity as a
freshly preserved scalar lambda. Coverage beyond the tested shapes
continues to be checked independently. -/
namespace Yulang.I146.C699.Local.ScalarLambda

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Controls (one field branchPair)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (draft)
open Yulang.I146.C699.Local.Lexical (normalizeInput normalized_scalar_checked_principal)
open Yulang.I146.C699.Local.Seed.Covariant (GroundShownExact)

def ShownExact (i : Input s) : Prop :=
  ∃ rd : Readback (Port 1), display (.ground i) = some rd ∧
    ∀ out, Yulang.I142.C677.Declarative i out ↔ ∃ ρ, rd.Up s ρ out

theorem retained_ground_exact (i : Input s) (h : GroundShownExact i) : ShownExact i := by
  obtain ⟨rd,old,all⟩ := h
  exact ⟨rd,preserves_selected _ _ old,all⟩

theorem actual_one_exact : ShownExact one :=
  ⟨_,checked_scalar_abstraction_exact one _ _ rfl rfl rfl⟩

theorem actual_field_exact : ShownExact field :=
  retained_ground_exact _ (Yulang.I146.C699.Local.Seed.Covariant.exact_ground_of_draft _ _ _ rfl rfl)

theorem actual_branch_pair_exact : ShownExact branchPair :=
  retained_ground_exact _ (Yulang.I146.C699.Local.Seed.Covariant.exact_ground_of_draft _ _ _ rfl rfl)

def identity : Input 1 := ⟨[],[],.lam (.var 0)⟩

theorem actual_identity_exact : ShownExact identity :=
  ⟨_,checked_scalar_abstraction_exact identity _ _ rfl rfl rfl⟩

theorem top_level_poly_still_pending :
    display (Program.ground (n := 1) Yulang.I145.C696.Controls.polyId) = none := rfl

end Yulang.I146.C699.Local.ScalarLambda
