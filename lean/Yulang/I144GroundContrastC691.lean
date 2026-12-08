import Yulang.I144GroundPrincipalC691
import Yulang.I144RemainingBoundaryC691

namespace Yulang.I144.C691.GroundContrast
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open C691.GroundControls
open C691.GroundPrincipal (actual_principal)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C689

def boolValue : Computation := pure (.base .bool)
def intValue : Computation := pure (.base .int)
def unitValue : Computation := pure (.base .unit)
def fieldBody := C690.Controls.field.body

def fieldPacket : Composed.Packet ([] : List (Yulang.I143.C688.SymbolicCenter.Ref 1)) fieldBody :=
  (Composed.compile [] fieldBody).get (by rfl)

theorem field_inhabited : ∃ out, Declarative C690.Controls.field out := by
  let v : Fin 1 → Common.Ty := fun _ => .base .unit
  refine ⟨fieldPacket.code.read v,(fieldPacket.exact v _).mpr ⟨?_,comp_refl _⟩⟩
  refine ⟨⟨trivial,⟨trivial,trivial,Common.exactEmpty_below_width⟩,?_⟩,⟨_,rfl⟩⟩
  exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl

theorem branch_pair_inhabited : ∃ out, Declarative C690.Controls.branchPair out := by
  have first : Typing [] [] (.fst (.pair (.lit .int) (.lit .bool)) : CommonEffectRecursiveSource.Expr 1) intValue := by
    refine .fst (a := intValue.1) (b := boolValue.1) (er := Common.rowEmpty) (.pair (.lit (comp_refl intValue)) (.lit (comp_refl boolValue)) ?_) (comp_refl _)
    exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  have second : Typing [] [] (.snd (.pair (.lit .unit) (.lit .int)) : CommonEffectRecursiveSource.Expr 1) intValue := by
    refine .snd (a := unitValue.1) (b := intValue.1) (er := Common.rowEmpty) (.pair (.lit (comp_refl unitValue)) (.lit (comp_refl intValue)) ?_) (comp_refl _)
    exact ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  exact ⟨_,.branch (.lit (comp_refl boolValue)) first second (comp_refl _)⟩

theorem mixed_branch_inhabited : ∃ out, Declarative mixedBranch out :=
  ⟨_,.branch (.lit (comp_refl boolValue)) (.lit (comp_refl boolValue)) (.lit (comp_refl intValue)) (comp_refl _)⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

local instance (i : Input 1) : Decidable i.Admissible := C690.EntryPoint.admitted i

theorem field_principal :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.field)).results,
      ∀ out, Declarative C690.Controls.field out ↔ p.Up () out :=
  actual_principal _ (by decide) (by decide +kernel) field_certificate rfl field_inhabited

theorem branch_pair_principal :
    ∃ p ∈ (run (C690.Controls.ground C690.Controls.branchPair)).results,
      ∀ out, Declarative C690.Controls.branchPair out ↔ p.Up () out :=
  actual_principal _ (by decide) (by decide +kernel) branch_pair_certificate rfl branch_pair_inhabited

theorem mixed_branch_principal :
    ∃ p ∈ (run (C690.Controls.ground mixedBranch)).results, ∀ out, Declarative mixedBranch out ↔ p.Up () out :=
  actual_principal _ (by decide) (by decide +kernel) mixed_branch_certificate rfl mixed_branch_inhabited

def absentPacket : Composed.Packet ([] : List (Yulang.I143.C688.SymbolicCenter.Ref 1)) absentField.body :=
  (Composed.compile [] absentField.body).get (by rfl)

theorem absent_field_no_type (out : Computation) : ¬ Declarative absentField out := by
  intro t
  let v : Fin 1 → Common.Ty := fun _ => .base .unit
  obtain ⟨_,unavailable,seen⟩ := ((absentPacket.exact v out).mp t).1
  change CommonPayloadProjection.fieldType [] 9 (Common.record 7 (.base .bool) Common.exactEmpty) = some unavailable at seen
  have no : CommonPayloadProjection.fieldType [] 9 (Common.record 7 (.base .bool) Common.exactEmpty) = none := rfl
  rw [no] at seen
  contradiction

theorem internal_union_kept :
    run (C690.Controls.ground C690.Controls.unionFixture) =
      original (C690.Controls.ground C690.Controls.unionFixture) := rfl

end Yulang.I144.C691.GroundContrast
