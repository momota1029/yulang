import Yulang.GeneralDeclarativeI65I74G19Goal533
import Yulang.GeneralDeclarativeI65I74G19ClassCoherence533

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralDeclarativeI65.I72 (FitsFull Model)
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open GeneralNominalDemandMerging (SameInputs)
open PresenceNormalForm (All)

/-- The first actual output of the same name supplies an optional
basis for the equations *inside an already existing input class*.
It never chooses the merged child to report and never deletes a
member, original request, named output, or original ordinal. -/
def firstOutputOfName533 (rows : List SiteRow) (n : Nat) : Option SiteRow :=
  rows.find? (·.name == n)

theorem basis_row_is_an_original_row_for_each_original_name533 (rows : List SiteRow) :
    IsOriginalRepresentative (firstOutputOfName533 rows) rows := by
  intro a am
  have defined : (firstOutputOfName533 rows a.name).isSome := by
    unfold firstOutputOfName533
    apply List.find?_isSome.mpr
    exact ⟨a,am,by simp⟩
  let witness := (firstOutputOfName533 rows a.name).get defined
  have locate : firstOutputOfName533 rows a.name = some witness :=
    (Option.some_get defined).symm
  have named : (witness.name == a.name) = true :=
    List.find?_some (p := fun x : SiteRow => x.name == a.name) (a := witness) locate
  exact ⟨witness,locate,List.mem_of_find?_eq_some locate,beq_iff_eq.mp named⟩

def finiteClassAtoms533 (rows : List SiteRow) :=
  suppliedClassStar (firstOutputOfName533 rows) rows

theorem finite_class_atoms_implement_exactly_all_original_same_name_obligations533
    (m : Assignment) (rows : List SiteRow) :
    All CommonNominalFullCarrier.model m (finiteClassAtoms533 rows) ↔ ExactClass m rows :=
  (same_name_star_and_full_pairs_have_exactly_same_model_constraints _ _ _
    (basis_row_is_an_original_row_for_each_original_name533 rows)).trans
    (exact_original_pair_atoms_model_all_same_name_rows _ _)

theorem exact_conflict_bit_is_about_old_fits_after_adding_only_the_name_class_equations533
    {s q} (c : OriginalClass533 s q) :
    ClassConflict533 c ↔
      ¬ ∃ m : Model, FitsFull s m ∧ All CommonNominalFullCarrier.model m.assignment (finiteClassAtoms533 c.rows) := by
  unfold ClassConflict533
  constructor
  · intro clash
    rintro ⟨m,old,atoms⟩
    exact clash ⟨m,old,(finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mp atoms⟩
  · intro clash
    rintro ⟨m,old,atoms⟩
    exact clash ⟨m,old,(finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mpr atoms⟩

theorem unrelated_names_do_not_make_a_new_model_constraint533
    (m : Assignment) (rows : List SiteRow)
    (separate : ∀ a ∈ rows, ∀ b ∈ rows, a.name = b.name → a.target = b.target) :
    All CommonNominalFullCarrier.model m (finiteClassAtoms533 rows) := by
  apply (finite_class_atoms_implement_exactly_all_original_same_name_obligations533 ..).mpr
  intro a ha b hb h
  have same := separate a ha b hb h
  rw [same]
  exact ⟨subtype_refl _,subtype_refl _⟩

/-- Separate input classes cannot share a genuine, independently
grounded original possible member. Equal output names play no role. -/
theorem a_common_actual_input_member_identifies_the_two_input_classes533
    {roles} {models : Assignment → Prop} {a b member : GeneralNominalDemandMerging.Site roles}
    (fromA : SameInputs models a member) (fromB : SameInputs models b member) :
    SameInputs models a b :=
  same_unnamed_inputs_on_a_common_original_model_family_are_transitive533
    fromA (same_unnamed_inputs_on_a_common_original_model_family_are_symmetric533 fromB)

end Yulang.MergedChild533
