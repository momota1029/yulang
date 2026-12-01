import Yulang.GeneralDeclarativeI65I74SourceSupplyPairedWorklist503
import Yulang.GeneralDeclarativeI65I74SourceSupplyClashCatalogue503
import Yulang.GeneralDeclarativeI65I74SourceSupplySignedReplay502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)
open OpenTail414 (exactExpressionHead496 projectedAliasGraph496 projected_alias_graph_exact496)

def readClashOriginStart503 (p : FullProblem) (key : G06ConflictKey498) : Option (Expr × Capture) := do
  let (ord,d) ← rosterCell485 p key.index
  if ord ≠ key.ordinal then none else do
    let pattern ← d.head[key.headArgument]?
    let arg ← p.old.root.demand.arguments[key.headArgument]?
    if captureKey498 arg ≠ key.originalArgument then none else do
      let cur := p.old.state.core.current
      let code ← translate (authoredRegistry cur).constructors
        (interpretation cur.environment.source.snapshot) pattern
      pure (code,arg)

theorem executable_clash_start_is_exactly_its_original_roster_and_translated_argument503
    (p : FullProblem) (key : G06ConflictKey498) (code : Expr) (arg : Capture) :
    readClashOriginStart503 p key = some (code,arg) ↔
    ∃ d pattern, OriginalRosterCell485 p key.index (key.ordinal,d) ∧
      d.head[key.headArgument]? = some pattern ∧
      p.old.root.demand.arguments[key.headArgument]? = some arg ∧
      captureKey498 arg = key.originalArgument ∧
      translate (authoredRegistry p.old.state.core.current).constructors
        (interpretation p.old.state.core.current.environment.source.snapshot) pattern = some code := by
  constructor
  · intro ran
    simp only [readClashOriginStart503,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨⟨ord,d⟩,roster,ran⟩ := ran
    by_cases located : ord = key.ordinal
    · subst ord
      simp only [ne_eq,not_true_eq_false,ite_false,Option.bind_eq_some_iff] at ran
      obtain ⟨pat,headAt,root,argAt,ran⟩ := ran
      by_cases names : captureKey498 root = key.originalArgument
      · simp only [names,not_true_eq_false,ite_false,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨found,translation,rfl,rfl⟩ := ran
        exact ⟨d,pat,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster,
          headAt,argAt,names,translation⟩
      · simp [names] at ran
    · simp [located] at ran
  · rintro ⟨d,pat,roster,head,argAt,names,translation⟩
    have cell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster
    simp [readClashOriginStart503,cell,head,argAt,names,translation]

def checkIndependentClash503 {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) : Bool :=
  match readClashOriginStart503 p key with
  | none => false
  | some (expectedCode,arg) =>
    let cur := p.old.state.core.current
    (pairedOriginSearch503 cur.ordinary.equations (expectedCode,.variable arg.center)).any
        (fun (leaf,atName) => decide (exactExpressionHead496 leaf = some key.expected) &&
          eqExpr atName (.variable key.originalSite)) &&
      (decide (key.equation ∈ GeneralDeclarativeWitnessOrigins350.visible s.table) &&
        (projectedAliasGraph496 cur.ordinary s.table key.originalSite key.equation.left &&
          (decide (exactExpressionHead496 key.equation.right = some key.found) &&
            decide (key.found ≠ key.expected))))

/-- The algorithm has no model input and proves exactly the independent
clash-location judgment. An all-old-model refutation is a separate duty. -/
theorem the_computable_source_clash_test_is_exact_for_every_independent_ledger503
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) :
    checkIndependentClash503 s key = true ↔ KnownClash502 s key := by
  obtain ⟨attached⟩ := s.tableAttached
  have rowAgreement (row) :
      row ∈ (GeneralDeclarativeOrigins321.restriction
        (GeneralDeclarativeWitnessOrigins350.support attached)).equations ↔
      row ∈ (GeneralDeclarativeOrigins321.restriction s.backed).equations :=
    (GeneralDeclarativeWitnessOrigins350.visible_iff attached row).trans (s.visible row)
  have sameAlias : projectedAliasGraph496 p.old.state.core.current.ordinary s.table
      key.originalSite key.equation.left = true ↔
      GeneralDeclarativeLowerKnown321.Alias (GeneralDeclarativeOrigins321.restriction s.backed)
        key.originalSite key.equation.left := by
    refine (projected_alias_graph_exact496 attached ..).trans ⟨?_,?_⟩
    · exact GeneralDeclarativeLowerKnown321.alias_mono rfl (fun row => (rowAgreement row).mp)
    · exact GeneralDeclarativeLowerKnown321.alias_mono rfl (fun row => (rowAgreement row).mpr)
  constructor
  · intro accepted
    cases opened : readClashOriginStart503 p key with
    | none => simp [checkIndependentClash503,opened] at accepted
    | some pair =>
      obtain ⟨code,arg⟩ := pair
      simp only [checkIndependentClash503,opened,Bool.and_eq_true,decide_eq_true_eq] at accepted
      obtain ⟨⟨leaf,physical⟩,reached,tag⟩ := List.any_eq_true.mp accepted.1
      simp only [Bool.and_eq_true,decide_eq_true_eq,eq_expr] at tag
      obtain ⟨expected,hasName⟩ := tag
      subst physical
      obtain ⟨path,written,actual⟩ :=
        (exact_finite_worklist_search_for_all_shared_original_probe_paths503 ..).mp reached
      obtain ⟨d,pattern,atRow,atHead,atArg,names,compiled⟩ :=
        (executable_clash_start_is_exactly_its_original_roster_and_translated_argument503 ..).mp opened
      exact ⟨d,pattern,arg,code,leaf,path,atRow,atHead,atArg,names,compiled,written,expected,actual,
        (s.visible _).mp accepted.2.1,sameAlias.mp accepted.2.2.1,accepted.2.2.2.1,accepted.2.2.2.2⟩
  · rintro ⟨d,pattern,arg,code,leaf,path,roster,atHead,atArg,names,compiled,source,expected,physical,
      backed,alias,found,different⟩
    have actual : readClashOriginStart503 p key = some (code,arg) :=
      (executable_clash_start_is_exactly_its_original_roster_and_translated_argument503 ..).mpr
        ⟨d,pattern,roster,atHead,atArg,names,compiled⟩
    have reachable := (exact_finite_worklist_search_for_all_shared_original_probe_paths503
      p.old.state.core.current.ordinary.equations (code,.variable arg.center) (leaf,.variable key.originalSite)).mpr
      ⟨path,source,physical⟩
    simp only [checkIndependentClash503,actual,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨List.any_eq_true.mpr ⟨(leaf,.variable key.originalSite),reachable,
      by simp [expected,eq_expr]⟩,
      (s.visible _).mpr backed,sameAlias.mpr alias,found,different⟩

def executableClashCatalogue503 {p : FullProblem} (s : SourceLedger502 p) :
    List (G06ConflictKey498 × List Nat) :=
  chooseClashCatalogue503 s (checkIndependentClash503 s)

theorem the_executable_catalogue_feeds_the_original_key_decoder_exactly503
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (token : List Nat) :
    readClashReceipt502 (executableClashCatalogue503 s) key token = true ↔
      KnownClash502 s key ∧ token = [] :=
  any_exact_key_classifier_compiles_to_the_existing_positive_conflict_reader503 s _
    (fun k _ => the_computable_source_clash_test_is_exact_for_every_independent_ledger503 s k) key token

theorem exact_positive_source_receipts_need_no_classical_selection_of_the_clash_keys503
    {p : FullProblem} (s : SourceLedger502 p) :
    (∀ key token, readClashReceipt502 (executableClashCatalogue503 s) key token = true →
      KnownClash502 s key) ∧
    (∀ key, KnownClash502 s key → ∃ token, readClashReceipt502 (executableClashCatalogue503 s) key token = true) :=
  ⟨fun key token yes => ((the_executable_catalogue_feeds_the_original_key_decoder_exactly503 s key token).mp yes).1,
   fun key yes => ⟨[],(the_executable_catalogue_feeds_the_original_key_decoder_exactly503 s key []).mpr
     ⟨yes,rfl⟩⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
