import Yulang.GeneralDeclarativeI65I74G19Input533
import Yulang.GeneralDeclarativeI65I74G19ClassAtoms533
import Yulang.GeneralDeclarativeI65I74G15ExactSource529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralDeclarativeI65 (Request AuthoredBodyFrame393 frameWhereKids400
  OriginalWhereRequest400 SourceHead)
open GeneralDeclarativeI65.I72 (FullState FitsFull Model)
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralNominalDemandMerging (SameInputs)
open GeneralNominalCommonBridge (Assignment)

abbrev WhereAt533 {pre : FullState} {q : Request} (f : AuthoredBodyFrame393 pre.base.core q) :=
  Fin (frameWhereKids400 f).length

def originalKid533 {pre : FullState} {q : Request}
    (f : AuthoredBodyFrame393 pre.base.core q) (i : WhereAt533 f) : Request :=
  (frameWhereKids400 f)[i]

def rowAtOriginal533 {pre : FullState} {q : Request}
    (f : AuthoredBodyFrame393 pre.base.core q) (i : WhereAt533 f)
    (j : Fin (originalKid533 f i).demand.outputs.length) : SiteRow :=
  let child := originalKid533 f i
  let out := child.demand.outputs[j]
  ⟨child.occurrence,i.val,j.val,out.name,out.target⟩

def inputModels533 (pre : FullState) : Assignment → Prop :=
  fun a => ∃ m : Model, FitsFull pre m ∧ m.assignment = a

/-- The original representative and verified input catalogue come from
the caller. The submitted report does not decide which actual clauses
belong to this class, how to choose a representative, or which candidates fit. -/
structure OriginalClass533 (pre : FullState) (q : Request) where
  frame : AuthoredBodyFrame393 pre.base.core q
  originalHead : SourceHead pre.base.core q frame.decl
  representative : WhereAt533 frame
  view : ∀ i : WhereAt533 frame,
    OriginalInputView533 (authoredRegistry pre.base.core.current).roles (originalKid533 frame i)
  included : WhereAt533 frame → Bool
  exactClass : ∀ i, included i = true ↔
    SameInputs (inputModels533 pre) (view representative).asOldSite (view i).asOldSite
  hasRepresentative : included representative = true

def OriginalClass533.headProblem {pre q} (c : OriginalClass533 pre q) : FullProblem :=
  ⟨pre,originalKid533 c.frame c.representative⟩

def OriginalClass533.positions {pre q} (c : OriginalClass533 pre q) : List (WhereAt533 c.frame) :=
  (List.finRange (frameWhereKids400 c.frame).length).filter c.included

def OriginalClass533.rows {pre q} (c : OriginalClass533 pre q) : List SiteRow :=
  c.positions.flatMap fun i => List.ofFn (rowAtOriginal533 c.frame i)

theorem original_position_is_included_exactly_on_actual_input_ground533
    {pre q} (c : OriginalClass533 pre q) (i : WhereAt533 c.frame) :
    i ∈ c.positions ↔
      SameInputs (inputModels533 pre) (c.view c.representative).asOldSite (c.view i).asOldSite := by
  rw [←c.exactClass i]
  simp [OriginalClass533.positions]

theorem class_lists_original_where_positions_without_duplicates533
    {pre q} (c : OriginalClass533 pre q) : c.positions.Nodup := by
  exact List.Pairwise.filter c.included (List.nodup_finRange _)

theorem whole_class_rows_are_exactly_the_original_output_positions533
    {pre q} (c : OriginalClass533 pre q) (row : SiteRow) :
    row ∈ c.rows ↔ ∃ i ∈ c.positions, ∃ j, row = rowAtOriginal533 c.frame i j := by
  simp only [OriginalClass533.rows,List.mem_flatMap,List.mem_ofFn]
  exact ⟨by rintro ⟨i,a,j,h⟩; exact ⟨i,a,j,h.symm⟩,
    by rintro ⟨i,a,j,h⟩; exact ⟨i,a,j,h.symm⟩⟩

theorem written_original_clause_supplies_its_physical_member533
    {pre q} (c : OriginalClass533 pre q) (i : WhereAt533 c.frame)
    (clause : GeneralDeclarations.Clause) (source : c.frame.decl.requirements[i.val]? = some clause) :
    originalKid533 c.frame i = OriginalWhereRequest400 q i.val (c.frame.whereFor clause) := by
  have found := GeneralDeclarativeI65.I72.OriginalWhere529.every_written_clause_keeps_its_same_instantiated_lexical_request529 c.frame i.val clause source
  have point : (frameWhereKids400 c.frame)[i.val]? = some (originalKid533 c.frame i) :=
    List.getElem?_eq_getElem i.isLt
  exact Option.some.inj (point.symm.trans found)

end Yulang.MergedChild533
