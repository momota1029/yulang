import Yulang.GeneralDeclarativeI65I74G08PlainNominalDisjoint517
import Yulang.GeneralDeclarativeI65I74G08WholePlainReplay517

set_option maxHeartbeats 22000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarationPatterns (normalize mergePayload)
open GeneralNominalCenteredHeadMatExpressions (Expr translate value)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeInspect321 (Inspects Visit PatternK2)
open GeneralDeclarativeK2Graph321 (View)
open CommonNominalFullCarrier (Ty Equivalent subtype_refl common_union_is_join)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def normalizedPlainPayloadCode517 : PlainTagTree517 → Expr
  | .binder n => .variable n
  | .merge l r =>
    if wholePlainPayloadPattern517 l = wholePlainPayloadPattern517 r then
      normalizedPlainPayloadCode517 l
    else .join (normalizedPlainPayloadCode517 l) (normalizedPlainPayloadCode517 r)

theorem translated_normalized_same_tag_head_uses_just_the_whole_plain_formula517
    (catalog : GeneralDeclarationPatterns.Constructors) (interpret : GeneralNominalInspection.Interpretation)
    (tree : PlainTagTree517) :
    translate catalog interpret (wholePlainPayloadPattern517 tree) =
      some (normalizedPlainPayloadCode517 tree) := by
  induction tree with
  | binder n => rfl
  | merge l r hl hr =>
    by_cases same : wholePlainPayloadPattern517 l = wholePlainPayloadPattern517 r
    · simpa only [wholePlainPayloadPattern517,mergePayload,normalizedPlainPayloadCode517,ite_eq_left same] using hl
    · simp [wholePlainPayloadPattern517,mergePayload,normalizedPlainPayloadCode517,same,translate,hl,hr]

theorem translated_normalized_g08_head_is_the_original_tag_and_no_new_constructor517
    (catalog : GeneralDeclarationPatterns.Constructors) (interpret : GeneralNominalInspection.Interpretation)
    (tag : Nat) (tree : PlainTagTree517) :
    translate catalog interpret (normalize (authoredPlainTagTree517 tag tree)) =
      some (.variant tag (normalizedPlainPayloadCode517 tree)) := by
  rw [every_plain_group_normalizes_to_the_same_tag_with_its_whole_plain_formula517]
  simp [translate,translated_normalized_same_tag_head_uses_just_the_whole_plain_formula517]

private theorem plain_payload_has_no_inspected_site517
    (tree : PlainTagTree517) (v : View) (atRoot actual : Nat) :
    ¬ Visit v atRoot (normalizedPlainPayloadCode517 tree) actual := by
  induction tree with
  | binder n =>
    intro hit
    change Visit v atRoot (.variable n) actual at hit
    cases hit with | here shape => cases shape
  | merge l r hl _ =>
    unfold normalizedPlainPayloadCode517
    split
    · exact hl
    · intro hit
      cases hit with | here shape => cases shape

theorem the_tag_is_inspected_but_no_plain_payload_arm_is_visited_by_the_original_rule517
    (tag : Nat) (tree : PlainTagTree517) (v : View) (atRoot actual : Nat) :
    Visit v atRoot (.variant tag (normalizedPlainPayloadCode517 tree)) actual ↔ actual = atRoot := by
  constructor
  · intro visited
    cases visited with
    | here _ => rfl
    | variant _ inside =>
      exact False.elim (plain_payload_has_no_inspected_site517 tree v _ _ inside)
  · rintro rfl
    exact .here .variant

theorem the_original_plain_merged_pattern_K2_is_exactly_at_the_tag_not_any_arm517
    (s : GeneralDeclarativeHead320.State) (root tag : Nat) (tree : PlainTagTree517) :
    PatternK2 s root (.variant tag (normalizedPlainPayloadCode517 tree)) ↔
      GeneralDeclarativeK2Alias321.AliasCycle s (GeneralDeclarativeGraphRows321.observed s) root := by
  constructor
  · rintro ⟨site,visit,cycle⟩
    have eq := (the_tag_is_inspected_but_no_plain_payload_arm_is_visited_by_the_original_rule517
      tag tree _ root site).mp visit
    exact eq ▸ cycle
  · intro cycle
    exact ⟨root,.here .variant,cycle⟩

theorem a_join_of_two_equivalent_copies_has_the_same_whole_value517 {a b whole : Ty}
    (la : Equivalent a whole) (lb : Equivalent b whole) : Equivalent (.union a b) whole := by
  constructor
  · exact (common_union_is_join a b whole).mpr ⟨la.1,lb.1⟩
  · have injections := (common_union_is_join a b (.union a b)).mp (subtype_refl _)
    exact CommonNominalFullCarrier.subtype_trans la.2 injections.1

theorem normalized_plain_payload_after_capturing_all_its_authored_names_is_the_whole_value517
    (tree : PlainTagTree517) (vars : Mode → Nat → Ty) (mode : Mode) (whole : Ty)
    (all : ∀ n ∈ tree.binders, Equivalent (vars mode n) whole) :
    Equivalent (value vars mode (normalizedPlainPayloadCode517 tree)) whole := by
  induction tree with
  | binder n => exact all n List.mem_cons_self
  | merge l r hl hr =>
    have lAll := fun n h => all n (List.mem_append_left _ h)
    have rAll := fun n h => all n (List.mem_append_right _ h)
    unfold normalizedPlainPayloadCode517
    split
    · exact hl lAll
    · exact a_join_of_two_equivalent_copies_has_the_same_whole_value517 (hl lAll) (hr rAll)

theorem every_fit_sees_all_plain_binders_evaluate_to_the_written_join_without_adding_model_rows517
    {s q tag w} (actual : ExactPlainWholeRead517 s q tag w)
    (m : I72.Model) (fit : Fits s m)
    (vars : Mode → Nat → Ty)
    (provided : ∀ n ∈ actual.tree.binders, vars .actual n = (m.assignment actual.place.payload.center).1) :
    Equivalent (value vars .actual (normalizedPlainPayloadCode517 actual.tree))
      (.union
        (value (GeneralDeclarativeHead320.environment m.assignment) .actual actual.place.first)
        (value (GeneralDeclarativeHead320.environment m.assignment) .actual actual.place.second)) := by
  have all := normalized_plain_payload_after_capturing_all_its_authored_names_is_the_whole_value517
    actual.tree vars .actual (m.assignment actual.place.payload.center).1
    (fun n h => provided n h ▸ eqv_refl _)
  have established := (every_model_of_the_same_source_sees_all_three_tag_rows_and_the_actual_whole_join517
    actual.place m fit).2.2.2
  exact GeneralNominalCenteredHeadMatPatternSemantics.eqv_trans all established

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
