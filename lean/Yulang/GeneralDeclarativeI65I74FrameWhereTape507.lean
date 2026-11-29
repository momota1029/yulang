import Yulang.GeneralDeclarativeI65I74OptionOrderedTape507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeI65 ( AuthoredBodyFrame393 frameWhereKids400 children)
open GeneralDeclarations (Clause)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

structure WhereTapeEntry507 where
  index : Nat
  child : GeneralDeclarativeI65.Request
  wires : List G06WhereWire499

/-- All request metadata is obtained from the original frame's own demand, not
from a new interpretation of this clause as an independently found candidate. -/
def originalFrameChildAt507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q)
    (i : Nat) (cl : Clause) : GeneralDeclarativeI65.Request :=
  ⟨q.occurrence ++ [i],(f.whereFor cl).demand⟩

theorem exact_frame_child_at_every_original_clause507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) (i : Nat) {cl : Clause}
    (atIx : f.decl.requirements[i]? = some cl) :
    (frameWhereKids400 f)[i]? = some (originalFrameChildAt507 f i cl) := by
  simp [frameWhereKids400,children,AuthoredBodyFrame393.clauses,List.getElem?_zipIdx,
    atIx,originalFrameChildAt507]

def frameClauseInputsHaveOldMeaning507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request}
    (f : AuthoredBodyFrame393 s q) (child : GeneralDeclarativeI65.Request) (cl : Clause) : Prop :=
  All₂ (WhereArg s.current.ordinary (authoredRegistry s.current).constructors
    (interpretation s.current.environment.source.snapshot) f.names.input)
    child.demand.arguments cl.arguments

def wholeFrameWhereInputsHaveOldMeaning507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) : Prop :=
  ∀ (i : Nat) (cl : Clause) (child : GeneralDeclarativeI65.Request), f.decl.requirements[i]? = some cl →
    (frameWhereKids400 f)[i]? = some child → frameClauseInputsHaveOldMeaning507 f child cl

def findWhereTapeEntryOn507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q)
    (tab : IndexedPathTable506) (p : Clause × Nat) : Option WhereTapeEntry507 := do
  let (cl,i) := p
  let ws ← findOriginalWhereInputsOnTable507 s.current.ordinary tab (authoredRegistry s.current).constructors
    (interpretation s.current.environment.source.snapshot) f.names (f.placement.compound cl) 0 cl.arguments
  pure ⟨i,originalFrameChildAt507 f i cl,ws⟩

def findWholeOriginalWhereTape507 {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request}
    (f : AuthoredBodyFrame393 s q) : Option (List WhereTapeEntry507) :=
  f.decl.requirements.zipIdx.mapM (findWhereTapeEntryOn507 f (originalIndexedBoundTable506 s.current.ordinary))

theorem found_where_tape_row_has_original_location_and_ordered_old_check507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) (i : Nat) (cl : Clause)
    {entry : WhereTapeEntry507}
    (found : findWhereTapeEntryOn507 f (originalIndexedBoundTable506 s.current.ordinary) (cl,i) = some entry) :
    entry.index = i ∧ entry.child = originalFrameChildAt507 f i cl ∧
    checkG06RecursiveClauseInputs499 s.current.ordinary (authoredRegistry s.current).constructors
      (interpretation s.current.environment.source.snapshot) f.names (f.placement.compound cl) 0 cl.arguments entry.wires = true := by
  change (Option.bind _ (fun ws => some (⟨i,originalFrameChildAt507 f i cl,ws⟩ : WhereTapeEntry507))) = _ at found
  obtain ⟨ws,hw,found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  exact ⟨rfl,rfl,returned_on_table_where_inputs_pass_old_checker507 _ _ _ _ _ _ _ hw⟩

theorem found_whole_where_tape_keeps_the_ordered_child_and_check507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q)
    {rows : List WhereTapeEntry507} (found : findWholeOriginalWhereTape507 f = some rows) :
    rows.length = f.decl.requirements.length ∧
    ∀ (i : Nat) (cl : Clause), f.decl.requirements[i]? = some cl →
      ∃ entry, rows[i]? = some entry ∧ entry.index = i ∧
        (frameWhereKids400 f)[i]? = some entry.child ∧
        checkG06RecursiveClauseInputs499 s.current.ordinary (authoredRegistry s.current).constructors
          (interpretation s.current.environment.source.snapshot) f.names (f.placement.compound cl) 0 cl.arguments entry.wires = true := by
  obtain ⟨count,positions⟩ := successful_ordered_mapM_keeps_getElem_and_length507 _ _ found
  refine ⟨by simpa using count.symm,?_⟩
  intro i cl atIx
  have atZip : f.decl.requirements.zipIdx[i]? = some (cl,i) := by simp [List.getElem?_zipIdx,atIx]
  have h := positions i
  rw [atZip] at h
  have bounded : i < rows.length := by
    rw [← count]
    simpa using (List.getElem?_eq_some_iff.mp atIx).1
  let row := rows[i]
  have rowAt : rows[i]? = some row := List.getElem?_eq_getElem bounded
  rw [rowAt] at h
  have result : findWhereTapeEntryOn507 f (originalIndexedBoundTable506 s.current.ordinary) (cl,i) = some row := h.symm
  obtain ⟨sameIndex,sameChild,passes⟩ := found_where_tape_row_has_original_location_and_ordered_old_check507 f i cl result
  exact ⟨row,rowAt,sameIndex,sameChild ▸ exact_frame_child_at_every_original_clause507 f i atIx,passes⟩

theorem found_where_tape_row_forces_the_actual_child_meaning507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) (i : Nat) (cl : Clause)
    {entry : WhereTapeEntry507}
    (found : findWhereTapeEntryOn507 f (originalIndexedBoundTable506 s.current.ordinary) (cl,i) = some entry) :
    frameClauseInputsHaveOldMeaning507 f (originalFrameChildAt507 f i cl) cl := by
  have produced := found
  change (Option.bind _ (fun ws => some (⟨i,originalFrameChildAt507 f i cl,ws⟩ : WhereTapeEntry507))) = _ at produced
  obtain ⟨ws,hw,_⟩ := Option.bind_eq_some_iff.mp produced
  -- Recover the checked positive argument witnesses rather than a new capture.
  unfold frameClauseInputsHaveOldMeaning507 originalFrameChildAt507 AuthoredBodyFrame393.whereFor
  change All₂ _ (GeneralDeclarativeSourceEmission322.inputs _ _ 0 _) _
  apply (ordered_original_where_input_search_exact507 _ _ _ _ _ _ _).mp
  exact Option.isSome_iff_exists.mpr ⟨ws,hw⟩

theorem where_tape_entry_exists_exactly_for_original_arguments507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) (i : Nat) (cl : Clause) :
    (findWhereTapeEntryOn507 f (originalIndexedBoundTable506 s.current.ordinary) (cl,i)).isSome = true ↔
      frameClauseInputsHaveOldMeaning507 f (originalFrameChildAt507 f i cl) cl := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp h
    exact found_where_tape_row_forces_the_actual_child_meaning507 f i cl he
  · intro h
    unfold frameClauseInputsHaveOldMeaning507 originalFrameChildAt507 AuthoredBodyFrame393.whereFor at h
    change All₂ _ (GeneralDeclarativeSourceEmission322.inputs _ _ 0 _) _ at h
    obtain ⟨ws,hw⟩ := Option.isSome_iff_exists.mp (ordered_on_table_where_inputs_complete507 _ _ _ _ _ _ _ h)
    simp [findWhereTapeEntryOn507,hw]

theorem whole_where_tape_is_exact_for_every_ordered_original_clause507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q) :
    (findWholeOriginalWhereTape507 f).isSome = true ↔ wholeFrameWhereInputsHaveOldMeaning507 f := by
  rw [findWholeOriginalWhereTape507,ordered_mapM_succeeds_exactly_when_each_position_could_succeed507]
  constructor
  · intro h i cl child atCl atChild
    have zip : f.decl.requirements.zipIdx[i]? = some (cl,i) := by simp [List.getElem?_zipIdx,atCl]
    have input := h (cl,i) (List.mem_of_getElem? zip)
    have same := Option.some.inj (atChild.symm.trans (exact_frame_child_at_every_original_clause507 f i atCl))
    subst child
    exact (where_tape_entry_exists_exactly_for_original_arguments507 f i cl).mp input
  · intro h pair mem
    obtain ⟨i,atIx⟩ := List.mem_iff_getElem?.mp mem
    rcases pair with ⟨cl,j⟩
    have pairAt : f.decl.requirements[i]?.map (fun y => (y,i)) = some (cl,j) := by
      simpa only [List.getElem?_zipIdx,Nat.zero_add] using atIx
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp pairAt
    obtain ⟨sameClause,sameIndex⟩ := Prod.mk.inj eq
    subst c
    subst j
    exact (where_tape_entry_exists_exactly_for_original_arguments507 f i cl).mpr
      (h i cl _ hc (exact_frame_child_at_every_original_clause507 f i hc))

theorem whole_where_tape_preserves_each_clause_in_any_one_old_model507
    {s : GeneralDeclarativeI65.State} {q : GeneralDeclarativeI65.Request} (f : AuthoredBodyFrame393 s q)
    (yes : (findWholeOriginalWhereTape507 f).isSome = true) (m : GeneralNominalCommonBridge.Assignment)
    (fit : GeneralDeclarativeHead320.Models s.current.ordinary m)
    (i : Nat) (cl : Clause) (child : GeneralDeclarativeI65.Request) (atCl : f.decl.requirements[i]? = some cl)
    (atChild : (frameWhereKids400 f)[i]? = some child) :
    All₂ (WhereMeaning (authoredRegistry s.current).constructors
      (interpretation s.current.environment.source.snapshot) f.names.input m)
      child.demand.arguments cl.arguments :=
  GeneralDeclarativeDemand320.where_args
    ((whole_where_tape_is_exact_for_every_ordered_original_clause507 f).mp yes i cl child atCl atChild) m fit

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
