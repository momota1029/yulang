import Yulang.I144CapturedReceiptsC691

/-! Exact and principal image of the unchanged entry on the captured
two-use source. The concrete receipts are never used as solver inputs. -/
namespace Yulang.I144.C691.CapturedActual
open C691.CapturedReceipts
open C691.DirectGround (directTest directTest_exact)
open C691.GroundControls (certified_image)
open C691.CapturedQuote
open C691.CapturedProof (input selected leftCount)
open Yulang.I142.C677 (Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (solveClause)
open Yulang.I143.C679
open Yulang.I143.C689

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem both_direct_certificate : directTest C690.Controls.both = true :=
  (directTest_exact _).mpr ⟨[bothLeft,bothRight],actual_raw,by
    change (CertifiedRigid.checked bothLeft && (CertifiedRigid.checked bothRight && true)) = true
    rw [left_check,right_check]
    rfl⟩

theorem actual_both_image (out : Computation) :
    Declarative C690.Controls.both out ↔
      ∃ a ∈ (run (C690.Controls.ground C690.Controls.both)).results, a.Up () out :=
  certified_image _ (by decide) (CapturedBatch.admissible _) both_direct_certificate out


theorem left_pool_nonsplitting :
    (CommonPresenceConstraintGraph.splitAtoms
      (CommonEffectPackedClauses.typeAtoms (CommonEffectPackedClauses.pack bothLeft))).pool.terms.all
      UniqueWorklist.noDefault = true := rfl

theorem selected_left_nonempty : ∃ a, a ∈ solveClause bothLeft := by
  let out := CapturedBatch.witnessed Common.rowEmpty [false,true]
  have typed : Declarative (input [false,true]) out := CapturedBatch.all_uses _ _
  have holds := (CapturedProof.selected_exact [false,true] out).mpr typed
  have clean := (Yulang.I141.C676.erase_zero_universals_exact (selected [false,true]) _).mpr holds
  obtain ⟨c,m,sat⟩ := (CommonEffectClauseNormalisation.normalise_exact _ _ actual_left _).mpr clean
  have eq := List.mem_singleton.mp m
  subst c
  obtain ⟨a,mem,_,_,_⟩ := CertifiedRigid.checked_readback bothLeft left_check out sat
  exact ⟨a,mem⟩

theorem left_one : (solveClause bothLeft).length = 1 := by
  obtain ⟨a,m⟩ := selected_left_nonempty
  exact Nat.le_antisymm (UniqueWorklist.clause_small bothLeft left_pool_nonsplitting) (List.length_pos_of_mem m)

theorem actual_both_principal :
    ∃ a ∈ (run (C690.Controls.ground C690.Controls.both)).results,
      ∀ out, Declarative C690.Controls.both out ↔ a.Up () out := by
  apply CapturedProof.principal_when_checked [false,true] (by decide) both_direct_certificate
  unfold leftCount
  rw [actual_left]
  change some (solveClause bothLeft ++ []).length = some 1
  rw [List.append_nil,left_one]

end Yulang.I144.C691.CapturedActual
