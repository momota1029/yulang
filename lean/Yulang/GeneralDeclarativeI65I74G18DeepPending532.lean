import Yulang.GeneralDeclarativeI65I74G18DeepControls532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
open CommonRoleOutermostResolver (Tree Summarizes Dictionary classification classification_exact)
open RetainedFull445 (eventRow)
open OriginalHandoff530 (traceRows530)

def heldRules : SourcePrimitives where
  elected st q e needs := rules.elected st q e needs ∧ q.occurrence ≠ [70,0,0]
  other st q verdict needs := rules.other st q verdict needs ∧ q.occurrence = [70,0,0]

def heldLeaf : SourceTrace heldRules s leafReq .pending none :=
  .other .pending leafSafe ⟨⟨rfl,rfl⟩,rfl⟩ .nil
def heldMid : SourceTrace heldRules s midReq (.selected 42 [.pending]) (some midEvent) :=
  .selected midEvent midSafe ⟨⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,by decide⟩ .nil (.cons heldLeaf .nil)
def heldRoot : SourceTrace heldRules s rootReq (.selected 41 [.selected 42 [.pending]]) (some rootEvent) :=
  .selected rootEvent rootSafe ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,by decide⟩ .nil (.cons heldMid .nil)

theorem same_written_root_and_nearer_child_do_not_complete_a_pending_leaf532 :
    classification (.selected 41 [.selected 42 [.pending]]) = .pending ∧
    (∀ d : Dictionary, ¬ Summarizes (.selected 41 [.selected 42 [.pending]]) (.selected d)) ∧
    (readWherePath532 heldRoot [0]).isSome = true ∧
    (readWherePath532 heldRoot [0,0]).isNone = true := by
  refine ⟨rfl,?_,rfl,rfl⟩
  intro d summary
  have verdict := (classification_exact ..).mpr summary
  change (CommonRoleOutermostResolver.Result.pending : CommonRoleOutermostResolver.Result) = .selected d at verdict
  cases verdict

theorem a_held_where_child_does_not_replace_or_duplicate_the_parent_writes532 :
    traceRows530 heldRoot = [eventRow rootEvent r0,eventRow midEvent m0] ∧
    readReleased532 false none [current] current = .noCurrentRelease := ⟨rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
