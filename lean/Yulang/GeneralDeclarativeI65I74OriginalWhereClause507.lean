import Yulang.GeneralDeclarativeI65I74OriginalWhereArg507

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning)
open GeneralDeclarativeSourceEmission322 (Names inputs useArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

def findOriginalWhereInputsOnTable507 (s : GeneralDeclarativeHead320.State) (tab : IndexedPathTable506) (cat : Constructors)
    (interp : Interpretation) (names : Names) (place : Nat → Capture) :
    Nat → List Pattern → Option (List G06WhereWire499)
  | _,[] => some []
  | i,p::ps => do
    let w ← findLocalWhereArgOnTable507 s tab cat interp names.input (useArg names (place i) p) p
    let ws ← findOriginalWhereInputsOnTable507 s tab cat interp names place (i+1) ps
    pure (w::ws)

theorem returned_on_table_where_inputs_pass_old_checker507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (names : Names) (place : Nat → Capture) (i : Nat) (ps : List Pattern) {ws : List G06WhereWire499}
    (found : findOriginalWhereInputsOnTable507 s (originalIndexedBoundTable506 s) cat interp names place i ps = some ws) :
    checkG06RecursiveClauseInputs499 s cat interp names place i ps ws = true := by
  induction ps generalizing i ws with
  | nil => cases found; rfl
  | cons p ps ih =>
    change (Option.bind _ (fun w => Option.bind _ (fun ws => some (w::ws)))) = _ at found
    obtain ⟨a,ha,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b,hb,found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    exact Bool.and_eq_true_iff.mpr ⟨returned_local_where_arg_passes_the_old_checker507 ha,ih _ hb⟩

theorem ordered_on_table_where_inputs_complete507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (names : Names) (place : Nat → Capture) (i : Nat) (ps : List Pattern)
    (h : All₂ (WhereArg s cat interp names.input) (inputs names place i ps) ps) :
    (findOriginalWhereInputsOnTable507 s (originalIndexedBoundTable506 s) cat interp names place i ps).isSome = true := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases h with
    | cons hd tl =>
      obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((local_where_arg_search_exactly_the_old_judgment507 ..).mpr hd)
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (ih (i+1) tl)
      simp [findOriginalWhereInputsOnTable507,ha,hb]

/-- One immutable old graph table is shared by all arguments and modes. -/
def findOriginalWhereInputs507 (s : GeneralDeclarativeHead320.State) (cat : Constructors)
    (interp : Interpretation) (names : Names) (place : Nat → Capture) :
    Nat → List Pattern → Option (List G06WhereWire499) :=
  findOriginalWhereInputsOnTable507 s (originalIndexedBoundTable506 s) cat interp names place

theorem returned_original_where_inputs_pass_the_old_checker507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (names : Names) (place : Nat → Capture) (i : Nat) (ps : List Pattern) {ws : List G06WhereWire499}
    (found : findOriginalWhereInputs507 s cat interp names place i ps = some ws) :
    checkG06RecursiveClauseInputs499 s cat interp names place i ps ws = true :=
  returned_on_table_where_inputs_pass_old_checker507 _ _ _ _ _ _ _ found

theorem ordered_original_where_inputs_complete507
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (names : Names) (place : Nat → Capture) (i : Nat) (ps : List Pattern)
    (h : All₂ (WhereArg s cat interp names.input) (inputs names place i ps) ps) :
    (findOriginalWhereInputs507 s cat interp names place i ps).isSome = true :=
  ordered_on_table_where_inputs_complete507 _ _ _ _ _ _ _ h

/-- Preserve the actual clause, placement, names, and child argument order. -/
def findOriginalWhereClause507 {p : FullProblem} (site : G06OriginalSite498 p) : Option (List G06WhereWire499) :=
  let cur := p.old.state.core.current
  findOriginalWhereInputs507 cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) site.frame.names
    (site.frame.placement.compound site.clause) 0 site.clause.arguments

theorem returned_original_where_clause_passes_at_this_same_site507
    {p : FullProblem} {site : G06OriginalSite498 p} {ws : List G06WhereWire499}
    (h : findOriginalWhereClause507 site = some ws) :
    checkG06OriginalRecursiveClause499 site ws = true :=
  returned_original_where_inputs_pass_the_old_checker507 _ _ _ _ _ _ _ h

theorem original_where_clause_search_exactly_for_the_actual_ordered_child507
    {p : FullProblem} (site : G06OriginalSite498 p) :
    (findOriginalWhereClause507 site).isSome = true ↔
      All₂ (WhereArg p.old.state.core.current.ordinary
        (authoredRegistry p.old.state.core.current).constructors
        (interpretation p.old.state.core.current.environment.source.snapshot) site.frame.names.input)
        site.child.demand.arguments site.clause.arguments := by
  constructor
  · intro h
    obtain ⟨ws,hw⟩ := Option.isSome_iff_exists.mp h
    exact (original_recursive_clause_has_exact_g06_where_read499 site).mp
      ⟨ws,returned_original_where_clause_passes_at_this_same_site507 hw⟩
  · intro h
    rw [g06_actual_child_keeps_the_literal_original_clause_ordinal498 site] at h
    exact ordered_original_where_inputs_complete507 _ _ _ _ _ _ _ h

theorem returned_original_clause_proves_each_argument_in_the_same_existing_model507
    {p : FullProblem} {site : G06OriginalSite498 p} {ws : List G06WhereWire499}
    (h : findOriginalWhereClause507 site = some ws) (m : GeneralNominalCommonBridge.Assignment)
    (fit : GeneralDeclarativeHead320.Models p.old.state.core.current.ordinary m) :
    All₂ (WhereMeaning (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) site.frame.names.input m)
      site.child.demand.arguments site.clause.arguments :=
  original_recursive_clause_uses_one_fitting_g06_model499 site ws
    (returned_original_where_clause_passes_at_this_same_site507 h) m fit

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
