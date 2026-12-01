import Yulang.GeneralDeclarativeI65I74G08ElectedPlainBody518
import Yulang.GeneralDeclarativeI65I74G07CheckPreparedSelected509

set_option maxHeartbeats 25000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Dictionary)
open GeneralDeclarativeWitnessTree349 (eqTree eqResult eq_tree eq_result dictionaryTree)
open WhereAssociated432 (compareWrites432 compare_writes_exact432)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 OriginalForestAddressed509 replayOriginalForest509
  originalForestRows509 decodeRowWrite509 exactForestWrites508 physical_forest_rows_reencode_the_exact_preorder_writes509
  every_addressed_forest_replays_its_original_event_order509 a_replayed_forest_uses_only_exact_catalogue_events509
  rawRootBit508 appendExactRows509 appending_original_target_rows_keeps_all_old_constraints509)
open OpenTail414 (check_raw_K2_is_original_RootCycle496)

def literalPlainRootDictionary518 {p : FullProblem}
    (root : LiteralG08Body518 p.old.state p.old.root) (kids : BuiltForest509 p root.kids) : Dictionary :=
  .node root.frame.decl.id kids.1

def literalPlainRootRows518 {p : FullProblem}
    (root : LiteralG08Body518 p.old.state p.old.root) (kids : BuiltForest509 p root.kids) :
    List (RetainedEquation p.state.base) :=
  (show List (RetainedEquation p.state.base) from root.rows) ++ originalForestRows509 kids.2

def literalPlainRootWrites518 {p : FullProblem}
    (root : LiteralG08Body518 p.old.state p.old.root) (kids : BuiltForest509 p root.kids) :
    List Check408.Write :=
  root.writes ++ exactForestWrites508 kids.2

theorem the_plain_root_and_legacy_where_keep_actual_preorder_and_exact_literal_writes518
    {p : FullProblem} (b : LiteralG08Body518 p.old.state p.old.root) (kids : BuiltForest509 p b.kids) :
    (literalPlainRootRows518 b kids).map decodeRowWrite509 = literalPlainRootWrites518 b kids := by
  unfold literalPlainRootRows518 literalPlainRootWrites518 LiteralG08Body518.writes
  rw [List.map_append]
  exact congrArg (List.map decodeRowWrite509 b.rows ++ ·)
    (physical_forest_rows_reencode_the_exact_preorder_writes509 kids.2)

def ExactPlainRootWithOriginalWhere518 {p : FullProblem}
    (read : ReadActualEvents509 p) (root : LiteralG08Body518 p.old.state p.old.root) (r : Checker408.Result) : Prop :=
  ¬ RootCycle p.old.state p.old.root ∧
  ∃ kids : BuiltForest509 p root.kids,
    OriginalForestAddressed509 read kids.2 ∧
    r.tree = dictionaryTree (literalPlainRootDictionary518 root kids) ∧
    r.verdict = .selected (literalPlainRootDictionary518 root kids) ∧
    r.writes = literalPlainRootWrites518 root kids

def checkPlainRootWithOriginalWhere518 {p : FullProblem}
    (read : ReadActualEvents509 p) (root : LiteralG08Body518 p.old.state p.old.root)
    (r : Checker408.Result) (wire : ForestCode509) : Bool :=
  if rawRootBit508 p then false else
    match replayOriginalForest509 read root.kids wire with
    | none => false
    | some kids =>
      let d := literalPlainRootDictionary518 root kids
      eqTree r.tree (dictionaryTree d) && eqResult r.verdict (.selected d) &&
        compareWrites432 r.writes (literalPlainRootWrites518 root kids)

theorem plain_root_and_legacy_kids_have_a_numeric_where_witness_iff_the_exact_original_report518
    {p : FullProblem} (read : ReadActualEvents509 p) (root : LiteralG08Body518 p.old.state p.old.root)
    (r : Checker408.Result) :
    (∃ wire, checkPlainRootWithOriginalWhere518 read root r wire = true) ↔
      ExactPlainRootWithOriginalWhere518 read root r := by
  constructor
  · rintro ⟨wire,run⟩
    cases bit : rawRootBit508 p
    · have clear : ¬RootCycle p.old.state p.old.root := fun cyc =>
        Bool.noConfusion (bit.symm.trans ((check_raw_K2_is_original_RootCycle496 p).mpr cyc))
      cases readKids : replayOriginalForest509 read root.kids wire with
      | none => simp [checkPlainRootWithOriginalWhere518,bit,readKids] at run
      | some kids =>
        have eqs : (r.tree = dictionaryTree (literalPlainRootDictionary518 root kids) ∧
            r.verdict = .selected (literalPlainRootDictionary518 root kids)) ∧
            r.writes = literalPlainRootWrites518 root kids := by
          simpa only [checkPlainRootWithOriginalWhere518,bit,readKids,Bool.false_eq_true,ite_false,
            Bool.and_eq_true_iff,eq_tree,eq_result,compare_writes_exact432] using run
        exact ⟨clear,kids,a_replayed_forest_uses_only_exact_catalogue_events509 read root.kids wire kids readKids,
          eqs.1.1,eqs.1.2,eqs.2⟩
    · simp [checkPlainRootWithOriginalWhere518,bit] at run
  · rintro ⟨clear,kids,actual,tree,verdict,writes⟩
    have bit : rawRootBit508 p = false :=
      Bool.eq_false_iff.mpr fun yes => clear ((check_raw_K2_is_original_RootCycle496 p).mp yes)
    obtain ⟨wire,found⟩ := every_addressed_forest_replays_its_original_event_order509 read kids.2 actual
    refine ⟨wire,?_⟩
    simp [checkPlainRootWithOriginalWhere518,bit,found,eq_tree,eq_result,compare_writes_exact432,
      tree,verdict,writes]

theorem every_original_write_of_this_plain_root_report_means_its_same_target_in_all_postfits518
    {p : FullProblem} (root : LiteralG08Body518 p.old.state p.old.root)
    (kids : BuiltForest509 p root.kids) (m : I72.Model)
    (fit : FitsFull (appendExactRows509 p (literalPlainRootRows518 root kids)).state m) :
    FitsFull p.state m ∧
      ∀ row ∈ literalPlainRootRows518 root kids, row.Means m :=
  (appending_original_target_rows_keeps_all_old_constraints509 p _ m).mp fit

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
