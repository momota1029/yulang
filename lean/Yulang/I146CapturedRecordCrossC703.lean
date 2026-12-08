import Yulang.I146CapturedRecordUsePublicC703
import Yulang.I146C702CrossChecks

/-! Cross-check the actual old nested-capture source, rather than a
surrogate syntax. A second packet checks that each identity read
increments the allocation counter even when no read's private slot
survives in the output. -/
namespace Yulang.I146.C703.Capture.Cross

open Yulang.I145.C697.Emitter
open Yulang.I146.C702.Cross (symbolicDeck symbolicField nestedCapturedControl)
open Yulang.I146.C702.Records (afterWidth)
open Yulang.I146.C702.Records.Policy (afterWidthReadback visitWith)
open Yulang.I146.C702.Records.UseModel (Tree)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I146.C698.Shared.Assembly (Centers Port)

def priorFields : Spine symbolicDeck := [(7,.data symbolicField),(9,.via 1 .formal)]
def priorTree : Tree := .pair .value (.pair (.call .int) (.call .bool))

theorem previous_resolved_source_is_literally_the_same_program :
    program priorFields priorTree = nestedCapturedControl := rfl

theorem previous_cross_control_has_exact_checked_models :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port 1),
      afterWidthReadback symbolicDeck nestedCapturedControl = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨symbolicDeck,nestedCapturedControl⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  have known : OneCaptured priorFields := by
    intro j mem
    change j ∈ [1] at mem
    exact List.mem_singleton.mp mem
  rw [← previous_resolved_source_is_literally_the_same_program]
  exact arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return _ _ known

def moreFields : Spine symbolicDeck :=
  [(7,.pair (.via 1 (.via 1 .formal)) (.via 1 (.data symbolicField))),
   (9,.variant 3 (.via 1 .formal)),
   (11,.data symbolicField)]

def moreUses : Tree := .pair (.pair .value (.call .int)) (.pair .value (.call .bool))

theorem four_capture_reads_are_charged_at_each_of_the_four_independent_uses :
    (visitWith afterWidth symbolicDeck [] (program moreFields moreUses) 0).map
      (fun (r,k) => (r.needs.length,k)) = some (0,26) := by
  have known : OneCaptured moreFields := by
    intro j mem
    change j ∈ [1,1,1,1] at mem
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using mem
  rw [actual_nested_let_uses_only_the_computed_artifacts _ _ known]
  rfl

end Yulang.I146.C703.Capture.Cross
