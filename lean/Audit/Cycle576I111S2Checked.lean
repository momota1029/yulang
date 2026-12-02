import Yulang.GeneralDeclarativeI65I74SurfaceS2Checked576
import Yulang.GeneralDeclarativeI65I74SurfaceS2Positive575

set_option maxRecDepth 18000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditChecked576
open SurfaceA1Goal570.Positive Checked576

private def original : Tape := Emit574.emittedTape seedFile 10
private theorem original_exact : ExactTape seedFile 10 seedCall original :=
  Emit574.executable_tape_has_every_original_field seed_scope seed_call

theorem original_reaches_checked_public_entry :
    ∃ p, checkedLower original = some p ∧ ExactPrefix seedFile 10 seedCall original p := by
  obtain ⟨p,h,exactness⟩ := Lower576.lower_of_exact_source seed_scope seed_call original_exact
  exact ⟨p,(checkedLower_accepts_original seed_scope seed_call original_exact).trans h,exactness⟩

theorem same_source_but_empty_links_is_rejected :
    checkedLower {original with links := []} = none := by
  have link : OriginalLink seedFile ⟨10,.methodRole,5⟩ :=
    ⟨seedCall,"ShowPack",seed_call,"a","x",⟨213,239⟩,rfl⟩
  exact checkedLower_rejects_erased_actual_links original_exact link

theorem same_source_but_non_call_address_is_rejected :
    checkedLower {original with callOwner := 9} = none := by
  apply checkedLower_rejects_moved_to_non_call original_exact
  intro c h
  change some (.recursive Positive575.writtenLoop : Statement) = some (.invocation c) at h
  cases Option.some.inj h

#eval (checkedLower original |>.isSome,
  checkedLower {original with links := []} |>.isSome,
  checkedLower {original with callOwner := 9} |>.isSome)

#print axioms checkedLower_accepts_original
#print axioms checkedLower_exact
#print axioms checkedLower_no_original_iff_none
#print axioms checkedLower_rejects_erased_actual_links
#print axioms checkedLower_rejects_moved_to_non_call
#print axioms original_reaches_checked_public_entry
#print axioms same_source_but_empty_links_is_rejected
#print axioms same_source_but_non_call_address_is_rejected
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.AuditChecked576
