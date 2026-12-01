import Yulang.GeneralDeclarativeI65I74G09NovelSiblingWrites523
import Yulang.GeneralDeclarativeI65I74G07PhysicalCatalogue509

namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
/-- Reuse the exact physical request comparison, including its
original occurrence, every argument, and every output address. -/
def eqOriginalWhereDemand523 (a b : I72.Request) : Bool :=
  @decide (a = b) (requestEq509 a b)

theorem original_where_demand_compare_iff_same_occurrence_and_all_fields523
    (a b : I72.Request) : eqOriginalWhereDemand523 a b = true ↔ a = b :=
  Iff.of_eq (@decide_eq_true_eq (a = b) (requestEq509 a b))

/-- The owner is read from the original independent catalogue. The
subject's exact child position is removed, and every other literal
where child must replay its entire selected forest. Failed reads
return none, not an empty successful batch. -/
def readG09SiblingRows523 {p : FullProblem} (read : ReadActualEvents509 p)
    (owner : I72.Request) (ownerSlot whereIdx : Nat) (wire : ForestCode509) :
    Option (List (RetainedEquation p.state.base)) := do
  let parent ← read owner ownerSlot
  let kids := parent.1.kids
  let focus ← kids[whereIdx]?
  if eqOriginalWhereDemand523 focus p.root then
    let siblings ← replayOriginalForest509 read (kids.eraseIdx whereIdx) wire
    pure (originalForestRows509 siblings.2)
  else none

/-- Independent characterization: an actual source parent, the subject
at its literal child position, and an addressed forest for all the
other literal children. The supplied fragment does not include a
producer for unresolved sibling transitions. -/
def OriginalG09SiblingRows523 {p : FullProblem} (read : ReadActualEvents509 p)
    (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (rows : List (RetainedEquation p.state.base)) : Prop :=
  ∃ parent : ActualEventCell509 p owner, read owner ownerSlot = some parent ∧
    parent.1.kids[whereIdx]? = some p.root ∧
    ∃ (ds : List CommonRoleOutermostResolver.Dictionary)
      (f : OriginalSelectedForest508 p (parent.1.kids.eraseIdx whereIdx) ds),
      OriginalForestAddressed509 read f ∧ rows = originalForestRows509 f

theorem a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523
    {p : FullProblem} (read : ReadActualEvents509 p) (owner : I72.Request)
    (ownerSlot whereIdx : Nat) (wire : ForestCode509) (rows : List (RetainedEquation p.state.base))
    (run : readG09SiblingRows523 read owner ownerSlot whereIdx wire = some rows) :
    OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows := by
  obtain ⟨parent,atParent,k⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨focus,atFocus,result⟩ := Option.bind_eq_some_iff.mp k
  change (if eqOriginalWhereDemand523 focus p.root then
      (replayOriginalForest509 read (parent.1.kids.eraseIdx whereIdx) wire).bind
        (fun f => some (originalForestRows509 f.2)) else none) = some rows at result
  by_cases eq : eqOriginalWhereDemand523 focus p.root = true
  · have eq' := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 ..).mp eq
    have bind : (replayOriginalForest509 read (parent.1.kids.eraseIdx whereIdx) wire).bind
        (fun f => some (originalForestRows509 f.2)) = some rows := by
      simpa only [eq,ite_true] using result
    obtain ⟨built,replayed,output⟩ := Option.bind_eq_some_iff.mp bind
    exact ⟨parent,atParent,eq' ▸ atFocus,built.1,built.2,
      a_replayed_forest_uses_only_exact_catalogue_events509 read _ wire built replayed,
      (Option.some.inj output).symm⟩
  · have no := Bool.eq_false_iff.mpr eq
    simp [no] at result

theorem every_independently_addressed_g09_sibling_pass_has_a_finite_original_reader_wire523
    {p : FullProblem} (read : ReadActualEvents509 p) (owner : I72.Request)
    (ownerSlot whereIdx : Nat) (rows : List (RetainedEquation p.state.base)) :
    (∃ wire, readG09SiblingRows523 read owner ownerSlot whereIdx wire = some rows) ↔
      OriginalG09SiblingRows523 read owner ownerSlot whereIdx rows := by
  constructor
  · rintro ⟨wire,run⟩
    exact a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523 read owner ownerSlot whereIdx wire rows run
  · rintro ⟨ownerCell,ownerRead,rootAt,ds,forest,addressed,rfl⟩
    obtain ⟨wire,run⟩ :=
      every_addressed_forest_replays_its_original_event_order509 read forest addressed
    have eq := (original_where_demand_compare_iff_same_occurrence_and_all_fields523 p.root p.root).mpr rfl
    exact ⟨wire,by simp [readG09SiblingRows523,ownerRead,rootAt,eq,run]⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
