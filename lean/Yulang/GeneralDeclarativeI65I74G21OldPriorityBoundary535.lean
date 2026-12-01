import Yulang.GeneralDeclarativeI65I74G21CheckedRawProjection535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace Yulang.G21OriginalKind535.Actual
open GeneralDeclarativePriority321 (Candidates CandidateRecurs Recurs RootRecurs)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeInspect321 (PatternK2)
open GeneralDeclarationPatterns (normalize)
open GeneralNominalCenteredHeadMatExpressions (translate)

def literalOnly : Candidates :=
  ⟨fun _ d => d = original,fun _ _ => False⟩

def rawRigid : State := {withRows with current := {withRows.current with ordinary := rawWith rigidLoop}}

private theorem old_candidate_cannot_read_the_full_mixed_projection :
    ¬ CandidateRecurs rawRigid.current.ordinary (authoredRegistry withRows.current)
      interp literalOnly q.demand := by
  rintro ⟨impl,⟨_,eq⟩,index,arg,pat,code,read,found,tr,_⟩
  change impl = original at eq
  subst impl
  have within := (List.getElem?_eq_some_iff.mp read).1
  have i : index = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ within)
  subst index
  have p : fullPattern = pat := Option.some.inj found
  rw [←p] at tr
  change translate cat interp (normalize fullPattern) = some code at tr
  rw [old_centered_translation_accepts_the_scalar_but_not_its_mixed_parent535.2] at tr
  cases tr

/-- Observable separation: the legacy priority test does not have a
centered translation for the mixed parent. The additional typed
projection cannot be silently identified with the legacy test. -/
theorem the_mixed_primitive_projection_is_not_the_old_candidate_recursion_test535 :
    ¬ Recurs rawRigid.current.ordinary (authoredRegistry withRows.current)
      interp literalOnly q.demand ∧
    projectOriginalMixedHead rawRigid q ok Fixture.complete = some projected ∧
    PatternK2 rawRigid.current.ordinary 1 projected := by
  refine ⟨?_,rfl,the_actual_rigid_child_can_have_K2_without_a_recursive_root535.2⟩
  intro claim
  rcases claim with root|candidate
  · exact the_actual_rigid_child_can_have_K2_without_a_recursive_root535.1 root
  · exact old_candidate_cannot_read_the_full_mixed_projection candidate

end Yulang.G21OriginalKind535.Actual
