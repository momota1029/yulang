import Yulang.I144GroundPreparedC691
import Yulang.I144LexicalControlsC691

namespace Yulang.I144.C691.GroundControls
open C690.Controls (echo echoBad one strip strip2 field branchPair)
open CommonEffectRequestGeneration (Computation)
open C690.Fragment (F)
open Yulang.I142.C677 (Input Declarative)
open C691.DirectGround (directTest directTest_exact direct_exact)
open C690.EntryPoint (admitted)
open Yulang.I143.C689
local instance (i : Input 1) : Decidable i.Admissible := admitted i

def absentField : Input 1 := { field with body := .field 9 (.record 7 (.lit .bool) .emptyRecord) }
def mixedBranch : Input 1 := { branchPair with body := .branch (.lit .bool) (.lit .bool) (.lit .int) }

theorem certified_image (i : Input 1) (inside : F (C690.Controls.ground i)) (ad : i.Admissible)
    (certified : directTest i = true) (out : Computation) :
    Declarative i out ↔ ∃ p ∈ (run (C690.Controls.ground i)).results, p.Up () out := by
  obtain ⟨cs,norm,good⟩ := (directTest_exact _).mp certified
  exact direct_exact i inside ad cs norm good out

set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

theorem one_certificate : directTest one = true := rfl
theorem branch_pair_certificate : directTest branchPair = true := rfl
theorem mixed_branch_certificate : directTest mixedBranch = true := rfl
theorem field_certificate : directTest field = true := rfl
theorem absent_field_certificate : directTest absentField = true := rfl

theorem branch_pair_image (out : Computation) :
    Declarative branchPair out ↔ ∃ p ∈ (run (C690.Controls.ground branchPair)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) branch_pair_certificate out

theorem mixed_branch_image (out : Computation) :
    Declarative mixedBranch out ↔ ∃ p ∈ (run (C690.Controls.ground mixedBranch)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) mixed_branch_certificate out

theorem field_image (out : Computation) :
    Declarative field out ↔ ∃ p ∈ (run (C690.Controls.ground field)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) field_certificate out

theorem absent_field_image (out : Computation) :
    Declarative absentField out ↔ ∃ p ∈ (run (C690.Controls.ground absentField)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) absent_field_certificate out

theorem strip_model_control (out : Computation) :
    Declarative strip out ↔ Declarative strip2 out :=
  StripModels.source_equiv _ _ _ _ out

theorem strip_certificate : directTest strip = true := rfl
theorem strip2_certificate : directTest strip2 = true := rfl

theorem strip_image (out : Computation) :
    Declarative strip out ↔ ∃ p ∈ (run (C690.Controls.ground strip)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) strip_certificate out

theorem strip2_image (out : Computation) :
    Declarative strip2 out ↔ ∃ p ∈ (run (C690.Controls.ground strip2)).results, p.Up () out :=
  certified_image _ (by decide) (by decide +kernel) strip2_certificate out

theorem strip_actual_images_equal (out : Computation) :
    (∃ p ∈ (run (C690.Controls.ground strip)).results, p.Up () out) ↔
    (∃ p ∈ (run (C690.Controls.ground strip2)).results, p.Up () out) :=
  (strip_image out).symm.trans ((strip_model_control out).trans (strip2_image out))

end Yulang.I144.C691.GroundControls
