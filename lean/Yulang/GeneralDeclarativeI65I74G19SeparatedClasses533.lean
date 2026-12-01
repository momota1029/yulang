import Yulang.GeneralDeclarativeI65I74G19ClassNormalForm533
import Yulang.GeneralDeclarativeI65I74G19TernaryRoster533

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open PresenceNormalForm (Atom All)

def separateClassAtoms533 (classes : List (List SiteRow)) : List (Atom Nat) :=
  classes.flatMap finiteClassAtoms533

/-- Scope is chosen by the original input catalogue before any output
equation is read. Reusing a name in two scopes contributes each
internal basis separately, never a cross-class generator. -/
theorem every_input_class_gets_its_own_output_constraints533
    (m : Assignment) (classes : List (List SiteRow)) :
    All CommonNominalFullCarrier.model m (separateClassAtoms533 classes) ↔
      ∀ block ∈ classes, ExactClass m block := by
  constructor
  · intro fitted block present
    apply (finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mp
    intro a exact
    exact fitted a (List.mem_flatMap.mpr ⟨block,present,exact⟩)
  · intro fitted a exact
    obtain ⟨block,present,h⟩ := List.mem_flatMap.mp exact
    exact (finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mpr
      (fitted block present) a h

theorem consistent_model_with_the_exact_rows_excludes_merged_child_rejection533
    {s q} (c : OriginalClass533 s q)
    {ledger : GeneralDeclarativeI65.I72.SourceSupport502.SourceLedger502 c.headProblem}
    (t : GeneralDeclarativeI65.I72.MergedAmbiguity522.G09Roster522 ledger 0
      (GeneralDeclarativeI65.I72.CandidateTape485.visible485 c.headProblem))
    (epoch : GeneralDeclarativeI65.I72.MergedAmbiguity522.G09Epoch522)
    (signed : Option GeneralDeclarativeI65.I72.CandidateTape485.PreElection485)
    (bit : Bool) (evidence : bit = true ↔ ClassConflict533 c)
    (m : GeneralDeclarativeI65.I72.Model) (before : GeneralDeclarativeI65.I72.FitsFull s m)
    (after : All CommonNominalFullCarrier.model m.assignment (finiteClassAtoms533 c.rows)) :
    (exactClassReport533 c t epoch signed bit).result ≠ .mergedChildConflict := by
  intro r
  have hit := (singleton_head_and_exact_conflict_are_both_needed_for_merged_child_rejection533 ..).mp r
  exact (evidence.mp hit.2.2.2.2.2)
    ⟨m,before,(finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mp after⟩

namespace TernaryLiteral

def firstOnly : SiteRow := ⟨[500,0],0,0,6,51⟩
def nextOnly : SiteRow := ⟨[500,1],1,0,6,52⟩

theorem wrongly_globalizing_one_name_creates_a_conflict_absent_from_the_separate_blocks533 :
    All CommonNominalFullCarrier.model originalModel.assignment
      (separateClassAtoms533 [[firstOnly],[nextOnly]]) ∧
    ¬ All CommonNominalFullCarrier.model originalModel.assignment
      (finiteClassAtoms533 [firstOnly,nextOnly]) := by
  constructor
  · apply (every_input_class_gets_its_own_output_constraints533 ..).mpr
    intro block member a ha b hb same
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;>
      cases List.mem_singleton.mp ha <;> cases List.mem_singleton.mp hb <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro wrong
    have models := (finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mp wrong
    have active := models firstOnly (by simp) nextOnly (by simp) rfl
    exact GeneralNominalCenteredHeadMatCompletionCollisionPackets.int_not_variant active

end TernaryLiteral
end Yulang.MergedChild533
