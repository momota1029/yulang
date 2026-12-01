import Yulang.GeneralDeclarativeI65I74G18CanonicalPort532

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
open ExactUnfinished531 (PortAuthority531 CompletedHeadReceipt531 PhysicalSite531 outputSite531)
open RetainedFull445 (eventRow)

def grantedNativeSource532 {R : SourcePrimitives} {pre : FullState}
    {root : OriginalCompleted532 R pre.base} (out : OriginalCompletedOutput532 root)
    (currentGrant : Prop) : PortAuthority531 pre.base :=
  fun site need => site = outputSite531 out.producer out.output ∧ need = out.need ∧ currentGrant

/-- Pass an existing checked grant, in the same literal postwrite
state, to the previous G17 lookup. The resulting head observation is
not a selected candidate, an execution order, or a new release rule. -/
def readGrantAsCompletedHead532
    {R : SourcePrimitives} {pre : FullState} {q : Request}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    (port : OriginalPort532 pre q out) (rev : Nat) {authorized : Prop}
    (catalogue : ExactPortCatalogue532 (canonicalOriginalPort532 port) rev authorized)
    (offered : ReleaseRecord532)
    (read : readOriginalPort532 (canonicalOriginalPort532 port) rev catalogue.entries offered = .reopened) :
    CompletedHeadReceipt531 R (completedPost532 pre root) (grantedNativeSource532 out authorized)
      (outputSite531 out.producer out.output) := by
  have gate := (original_port_reopening_reflects_current_supplied_authority532 _ rev catalogue offered).mp read
  exact ⟨out.need,out.event,out.diag,out.source,out.complete,rfl,⟨rfl,rfl,gate.2.2⟩,rfl,
    port.nominal.key,port.nominal.arguments,port.nominal.nominalCode,
    .inl (List.mem_of_getElem? (canonical_index_selects_the_original_typed_output_not_an_equal_duplicate532 pre out))⟩

theorem without_the_independent_grant_even_a_completed_exact_retained_output_is_not_a_G17_receipt532
    {R : SourcePrimitives} {pre : FullState}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    {s : PhysicalSite531} (notCurrent : ¬ authorized) :
    ¬ Nonempty (CompletedHeadReceipt531 R (completedPost532 pre root)
      (grantedNativeSource532 out authorized) s) := by
  rintro ⟨closed⟩
  exact notCurrent closed.allowed.2.2

theorem even_with_permission_a_completed_G17_receipt_cannot_move_to_a_different_source_site532
    {R : SourcePrimitives} {pre : FullState}
    {root : OriginalCompleted532 R pre.base} {out : OriginalCompletedOutput532 root}
    {s : PhysicalSite531} (atWrongSite : s ≠ outputSite531 out.producer out.output) :
    ¬ Nonempty (CompletedHeadReceipt531 R (completedPost532 pre root)
      (grantedNativeSource532 out authorized) s) := by
  rintro ⟨closed⟩
  exact atWrongSite closed.allowed.1

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532
