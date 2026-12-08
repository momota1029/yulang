import Yulang.I145DataPublicC698

/-! Controls apply the structural theorem to the existing authored tests.
No distinct recognizer or new entry is added. -/
namespace Yulang.I145.C698.Relation.Executed

open Yulang.I145.C698.Relation
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.OperationControl (source)
open Yulang.I144.C690.Controls (branchPair field)
open Yulang.I144.C695
open Yulang.I144.C690.Fragment (Program)
open CommonEffectRequestGeneration (Computation)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem branch_data : Data branchPair.body :=
  .branch (.lit _) (.fst (.pair (.lit _) (.lit _))) (.snd (.pair (.lit _) (.lit _)))

theorem field_data : Data field.body :=
  .field _ (.record _ (.lit _) (.record _ (.lit _) .empty))

theorem source_data (different : Bool) : Data (source different).ast :=
  .handler _ _ (.request _ (.lit _)) (.var _) (.var _)

theorem source_returned_code (different : Bool) :
    ∃ z, FiniteAdapter.checkedPreview (source different).table (source different).ast = some z := by
  cases different <;> exact ⟨_,rfl⟩

theorem source_actual_resume (different : Bool) :
    ∃ r : Receipt (Program.family (s := 1) (source different)),
      FamilyHandoff.run (source different) = .resumed r := by
  cases different <;> exact ⟨_,rfl⟩

theorem source_all_models (different : Bool) :
    ∃ (r : Receipt (Program.family (s := 1) (source different)))
      (z : {d : FiniteAdapter.Ready 1 // FiniteAdapter.visible d = true}),
      FamilyHandoff.run (source different) = .resumed r ∧
      FiniteAdapter.checkedPreview (source different).table (source different).ast = some z ∧
      ∀ (v : Fin 1 → Common.Ty) (out : Computation),
        FamilyHandoff.start (source different) = .deferred r.before ∧
        (r.before.Holds v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) ∧
        (r.plan.Up v out ↔ ∃ f : Fin z.val.cutoff → Computation, z.val.Up 1 (fixedCap v) f out) := by
  obtain ⟨r,h⟩ := source_actual_resume different
  obtain ⟨z,j⟩ := source_returned_code different
  exact ⟨r,z,h,j,fun v out => actual_deferred_data_readback _
    (source_data different) r h z j v out⟩

#guard (FiniteAdapter.checkedPreview ([] : Table 0) branchPair.body).isSome
#guard (FiniteAdapter.checkedPreview ([] : Table 0) field.body).isSome

end Yulang.I145.C698.Relation.Executed
