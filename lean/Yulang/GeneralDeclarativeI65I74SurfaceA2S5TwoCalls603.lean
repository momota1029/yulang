import Yulang.GeneralDeclarativeI65I74SurfaceA2S5SharedDecl603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Actual603

/-! One actual original file contains both a named item and a
self-record item passed to the same method name. These are distinct
physical call sites even though root candidate positions agree. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
open SurfaceA2Goal594.Actual
open S1 S1.File596 S5

def secondLabel603 : Call := {recLabelCall with binding := "later"}
def dualLabel603 : File :=
  fileOf (rows (.named "rose") (.named "rose") seedCall ++ [.call secondLabel603])

set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

theorem dual_label_has_two_written_calls_in_scope :
    SyntaxScope dualLabel603 ∧ CallAt dualLabel603 11 seedCall ∧ CallAt dualLabel603 12 secondLabel603 := by
  refine ⟨?_,rfl,rfl⟩
  exact (syntaxScope_fileOf_iff_grammar _).mpr (by decide)

theorem both_real_calls_have_equal_rosters_but_distinct_preparations :
    ∃ a b ss, rosterOriginal dualLabel603.text.toByteArray 11 = some (a,ss) ∧
      rosterOriginal dualLabel603.text.toByteArray 12 = some (b,ss) ∧
      a.declarations = b.declarations ∧ a ≠ b := by
  have h := dual_label_has_two_written_calls_in_scope
  have authored := authored_scope_has_exact_range h.1
  obtain ⟨a,ss,run,_⟩ := unchanged_scoped_s5_original_list_roster_holds _ _ _ _ authored h.2.1
  obtain ⟨b,tt,run',_⟩ := unchanged_scoped_s5_original_list_roster_holds _ _ _ _ authored h.2.2
  have same := original_known_list_calls_with_same_method_share_all_ordered_seats
    authored h.2.1 h.2.2 rfl
  rw [run,run'] at same
  have seats : ss = tt := Option.some.inj same
  subst tt
  exact ⟨a,b,ss,run,run',distinct_call_preparations_in_same_file_share_one_exact_typed_table run run',
    computed_preparations_at_distinct_written_calls_are_distinct
      authored h.2.1 h.2.2 (by decide) run run'⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
