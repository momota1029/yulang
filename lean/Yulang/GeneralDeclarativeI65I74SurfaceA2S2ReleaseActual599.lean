import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Actual599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ReleaseActual599

open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open SurfaceA1Goal570 (Located)
open S1.File596 S2 S2.Actual599

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def stoneText : String := "enum seed = one\n\nenum stone = pebble\n\nenum rose = flower\n\nenum azure = color\n\nrole Label 'a:\n    type out\n    our x.label: () -> str\n\nimpl Label seed:\n    type out = rose\n    our x.label u = \"seed\"\n\nimpl Label stone:\n    type out = azure\n    our x.label u = \"stone\"\n\nimpl Label (list 'a):\n    where 'a: Label(out = 'r)\n    type out = 'r\n    our xs.label u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\n\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [stone::pebble].label ()\n"
def stoneObserved : Prefix := ⟨11,[.root 11 ⟨502,526⟩,.namedItem 11 1 ⟨17,36⟩,.recursiveRhs 10 ⟨"loop","n",⟨474,488⟩,"next","loop","n"⟩],[(41,40)],[0,1,2],[0],[],[⟨5,0,.implResult,58,⟨5,.implDecl,⟨134,197⟩,.implRhs,.typeExpression,.typeDecl,⟨155,170⟩,⟨166,170⟩,"rose"⟩,⟨166,170⟩⟩,⟨6,1,.implResult,60,⟨6,.implDecl,⟨199,265⟩,.implRhs,.typeExpression,.typeDecl,⟨221,237⟩,⟨232,237⟩,"azure"⟩,⟨232,237⟩⟩,⟨7,2,.whereResult,63,⟨7,.implDecl,⟨267,364⟩,.whereRhs,.typeExpression,.typeNamedArgument,⟨309,317⟩,⟨315,317⟩,"'r"⟩,⟨314,317⟩⟩,⟨7,2,.implResult,62,⟨7,.implDecl,⟨267,364⟩,.implRhs,.typeExpression,.typeDecl,⟨323,336⟩,⟨334,336⟩,"'r"⟩,⟨334,336⟩⟩]⟩
def stoneAnchor : Located Stmt := ⟨⟨490,526⟩,.call stoneCall⟩

private theorem inserting_nonmatching_steps_only_changes_the_step_field
    (r : Prefix) (ss : List Step) (diff : ss ≠ r.preSteps) :
    firstDifferentField {r with preSteps := ss} r = some .prewritingSteps := by
  simp [firstDifferentField,orderedPrefixFields,fieldDiffers,diff]

/-- The existing reference's real later release is valid in its own
trace, but not as a preloaded step in the original S2 certificate. -/
theorem a_genuine_later_release_cannot_be_replayed_on_the_prewriting_side :
    checkPrefix stoneText.toByteArray 11 stoneObserved = true ∧
      ∃ s a grant, SourceAccepted releaseStone stoneCall s a ∧
        a.grant = some grant ∧ Step.release grant ∈ a.steps ∧
        auditOriginalPrefix stoneText.toByteArray 11
          {stoneObserved with preSteps := [.release grant]} = .differsAt .prewritingSteps ∧
        checkPrefix stoneText.toByteArray 11
          {stoneObserved with preSteps := [.release grant]} = false := by
  have auth : AuthoredFile stoneText.toByteArray releaseStone := by
    change AuthoredFile releaseStone.text.toByteArray releaseStone
    exact authored_scope_has_exact_range release_actual_canonical_grammar
  have prefixGood := reference_fixture_is_verified_without_a_selection_premise
    auth (s:=stoneAnchor) (r:=stoneObserved) rfl rfl rfl
  obtain ⟨s,a,done,grant,x,y,sa,_,_,_,_,_,_,_,_,g,_,_,_,ss⟩ :=
    release_fixture_has_a_completed_written_where_before_the_grant
  refine ⟨prefixGood.2.1,s,a,grant,sa,g,by rw [ss]; simp,?_⟩
  have bad : auditOriginalPrefix stoneText.toByteArray 11
        {stoneObserved with preSteps := [.release grant]} = .differsAt .prewritingSteps := by
    apply original_field_audit_reports_exactly_the_first_disagreement_of_an_authored_call.mpr
    refine ⟨releaseStone,stoneCall,stoneAnchor,auth,rfl,rfl,?_⟩
    have physical : stoneObserved = writtenPrefixRecord releaseStone 11 stoneCall stoneAnchor := rfl
    rw [←physical]
    exact first_different_field_iff_earlier_fields_all_agree.mp
      (inserting_nonmatching_steps_only_changes_the_step_field _ _ (by simp [stoneObserved]))
  exact ⟨bad,any_reported_field_error_is_not_a_positive_original_check bad⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2.ReleaseActual599
