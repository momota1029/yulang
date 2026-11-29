import Yulang.GeneralDeclarativeI65I74G06OriginalLowerChange498
import Yulang.GeneralDeclarativeI65I74TwoRoleOpenWhereFixture498
import Yulang.GeneralDeclarativeI65I74OriginalWhereExamplesFixture498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open OpenTail414.SpecX4 (tripletReportTable496 tripletReportAttached496
  lowerViaOutputAlias495 lowerOrdinaryValue495 realUpperTail494 realCenterTail494)
open OpenTail414 (intRow checkProjectedConstructor496 ProjectedConstructorChange496 NewlyUsableAlias496)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Origin Available Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag)

def twoRoleWrittenRows498 : List Equation :=
  [intRow 4,lowerOrdinaryValue495 99,realUpperTail494,realCenterTail494]

def isSuppliedCompletion498 (flag : Bool) (owner : Nat) : Prop :=
  flag = true ∧ owner = 77

def twoRoleEvidenceTable498 (flag : Bool) : Table :=
  tripletReportTable496 (if flag then [77] else [])

def twoRoleEvidenceAttached498 (flag : Bool) :
    Attached sourceProblem498.old.state.core.current.ordinary (twoRoleEvidenceTable498 flag) :=
  let a := tripletReportAttached496 (if flag then [77] else [])
  ⟨a.authored,a.produced⟩

def twoRoleIndependentSupport498 (flag : Bool) :
    Supported sourceProblem498.old.state.core.current.ordinary (isSuppliedCompletion498 flag) where
  derivesFrom e
    | .source => e ∈ twoRoleWrittenRows498
    | .output owner => e = lowerViaOutputAlias495 ∧ owner = 77
  ordinary := by
    intro eq origin arrived
    cases origin with
    | source => exact (twoRoleEvidenceAttached498 flag).authored arrived
    | output who =>
      obtain ⟨rfl,rfl⟩ := arrived
      exact (twoRoleEvidenceAttached498 flag).produced _ List.mem_cons_self

theorem two_role_support_uses_only_physically_written_or_completed_rows498 (flag : Bool) (row : Equation) :
    row ∈ (restriction (twoRoleIndependentSupport498 flag)).equations ↔
      row ∈ twoRoleWrittenRows498 ∨ (flag = true ∧ row = lowerViaOutputAlias495) := by
  rw [backed_iff]
  constructor
  · rintro ⟨origin,derived,there⟩
    cases there with
    | source => exact .inl derived
    | completed permit => exact .inr ⟨permit.1,derived.1⟩
  · rintro (written|⟨actual,rfl⟩)
    · exact ⟨.source,written,.source⟩
    · exact ⟨.output 77,⟨rfl,rfl⟩,.completed ⟨actual,rfl⟩⟩

theorem the_physical_table_agrees_with_the_independently_given_owner_completion498 (flag : Bool) :
    G06SupportExact498 (twoRoleIndependentSupport498 flag) (twoRoleEvidenceTable498 flag) := by
  refine ⟨⟨twoRoleEvidenceAttached498 flag⟩,?_ ,?_⟩
  · intro pair mem
    have same : pair = (lowerViaOutputAlias495,77) := List.mem_singleton.mp mem
    subst pair
    cases flag <;> simp [twoRoleEvidenceTable498,tripletReportTable496,
      OpenTail414.SpecX4.attachFieldIntReport496,OpenTail414.SpecX4.tripletAliasTable495,
      isSuppliedCompletion498]
  · intro row
    rw [two_role_support_uses_only_physically_written_or_completed_rows498]
    cases flag <;> simp [GeneralDeclarativeWitnessOrigins350.visible,twoRoleEvidenceTable498,
      tripletReportTable496,OpenTail414.SpecX4.attachFieldIntReport496,OpenTail414.SpecX4.tripletAliasTable495,
      twoRoleWrittenRows498]
    all_goals simp [or_assoc]

theorem independent_completion_changes_the_same_original_where_lower498 :
    (∀ tag, ¬ Knows (restriction (twoRoleIndependentSupport498 false)) exactSite498.argument.lower tag) ∧
    (∃ tag, Knows (restriction (twoRoleIndependentSupport498 true)) exactSite498.argument.lower tag) ∧
    ∃ att : Attached sourceProblem498.old.state.core.current.ordinary (twoRoleEvidenceTable498 true),
      ∃ tag, ProjectedConstructorChange496 (old := twoRoleEvidenceTable498 false) att exactSite498.argument.lower tag := by
  have before := the_physical_table_agrees_with_the_independently_given_owner_completion498 false
  have after := the_physical_table_agrees_with_the_independently_given_owner_completion498 true
  have unknown := (g06_negative_lower_test_is_exact_for_independent_support498 before exactSite498.argument.lower).mp
    (by decide +kernel)
  have known := (g06_positive_lower_test_is_exact_for_independent_support498 after exactSite498.argument.lower).mp
    (by decide +kernel)
  exact ⟨unknown,known,g06_newly_readable_original_argument_has_an_actual_new_route498
    before after exactSite498 unknown known⟩

theorem only_the_actual_producer_alias_becomes_visible_in_the_two_role_example498
    (row : Equation) (now : row ∈ GeneralDeclarativeWitnessOrigins350.visible (twoRoleEvidenceTable498 true))
    (notBefore : row ∉ GeneralDeclarativeWitnessOrigins350.visible (twoRoleEvidenceTable498 false)) : row = lowerViaOutputAlias495 := by
  have next := the_physical_table_agrees_with_the_independently_given_owner_completion498 true
  have before := the_physical_table_agrees_with_the_independently_given_owner_completion498 false
  rcases (two_role_support_uses_only_physically_written_or_completed_rows498 true row).mp
      ((next.2.2 row).mp now) with written|released
  · exact False.elim (notBefore ((before.2.2 row).mpr
      ((two_role_support_uses_only_physically_written_or_completed_rows498 false row).mpr (.inl written))))
  · exact released.2

theorem no_new_constructor_row_is_needed_to_release_the_actual_open_where498 :
    ∃ att : Attached sourceProblem498.old.state.core.current.ordinary (twoRoleEvidenceTable498 true),
      ∃ further : Equation, ∃ tag,
        further ∈ GeneralDeclarativeWitnessOrigins350.visible (twoRoleEvidenceTable498 false) ∧
        constructorTag further.right = some tag ∧
        NewlyUsableAlias496 (old := twoRoleEvidenceTable498 false) att exactSite498.argument.lower further.left := by
  obtain ⟨_,_,att,tag,row,present,typed,_uses,change⟩ :=
    independent_completion_changes_the_same_original_where_lower498
  have old : row ∈ GeneralDeclarativeWitnessOrigins350.visible (twoRoleEvidenceTable498 false) := by
    by_cases mem : row ∈ GeneralDeclarativeWitnessOrigins350.visible (twoRoleEvidenceTable498 false)
    · exact mem
    · have owner := only_the_actual_producer_alias_becomes_visible_in_the_two_role_example498 row present mem
      rw [owner] at typed
      contradiction
  rcases change with replaced|alias
  · exact False.elim (replaced old)
  · exact ⟨att,row,tag,old,typed,alias⟩

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
