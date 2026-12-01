import Yulang.GeneralDeclarativeI65I74SourceSupplyScalarProtocol502
import Yulang.GeneralDeclarativeI65I74G06FixedGoal500

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
open OpenTail414 (openRow openHead spanTailCode494 exactExpressionHead496)
open OpenTail414.SpecX4 (fullStrProblem494 strRow494 original)
open CandidateTape485
open G06Scope498
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Alias)
open GeneralDeclarativeBounds319 (Bound)
open GeneralNominalCenteredHeadMatExpressions (Expr)

private theorem scalarBoundIsReflexive502 {i j : Nat}
    (bound : Bound fullStrProblem494.old.state.core.current.ordinary.normal i j) :
    i = j := by
  induction bound with
  | interval h => cases h
  | constraint h => cases h
  | refl => rfl
  | trans _ _ one two => exact one.trans two

private theorem scalarSupportAliasIsReflexive502 {released : Bool} {a b : Nat}
    (same : GeneralDeclarativeLowerKnown321.Alias (restriction (strLedger502 released).backed) a b) :
    a = b := by
  induction same with
  | bounds h _ => exact scalarBoundIsReflexive502 h
  | forward membership =>
    have e := (strBacked502 released _).mp membership
    cases congrArg Equation.right e.2
  | backward membership =>
    have e := (strBacked502 released _).mp membership
    cases congrArg Equation.right e.2
  | trans _ _ one two => exact one.trans two

private theorem emptyProbeKeepsVariable502 (rows : List Equation)
    (closed : ∀ eq ∈ rows, ∀ j, eq.right ≠ .variable j)
    {a b : Nat} (probe : OriginProbe502 rows (.variable a) [] (.variable b)) : a = b := by
  cases probe with
  | here => rfl
  | chase first next =>
    cases next with
    | here => exact False.elim (closed _ first _ rfl)
    | chase _ _ => exact False.elim (closed _ first _ rfl)

private theorem pendingScalarRowsNonVariable502 :
    ∀ eq ∈ fullStrProblem494.old.state.core.current.ordinary.equations,
      ∀ j, eq.right ≠ .variable j := by
  intro eq there j
  change eq ∈ [openRow 0 20 1 2,strRow494 1] at there
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with rfl|rfl <;> intro e <;> cases e

private theorem intPatternOnlyTwoProbeEnds502
    {path : List OriginProbeStep502} {result : Expr}
    (probe : OriginProbe502 [] (spanTailCode494 20 8) path result) :
    (path = [] ∧ result = spanTailCode494 20 8) ∨
    (path = [.field 20] ∧ result = .primitive (.scalar .int) []) := by
  change OriginProbe502 [] (.record 20 (.primitive (.scalar .int) []) (.variable 8)) path result at probe
  cases probe with
  | here => exact .inl ⟨rfl,rfl⟩
  | field inner =>
    cases inner with
    | here => exact .inr ⟨rfl,rfl⟩
    | primitive typed someArg _ => simp at someArg

theorem scalar_probe_knowability_is_exactly_this_original_released_key502
    (released : Bool) (key : G06ConflictKey498) :
    KnownClash502 (strLedger502 released) key ↔ released = true ∧ key = strKey502 := by
  constructor
  · rintro ⟨d,pattern,root,head,expected,path,roster,atHead,atArg,names,translated,
      declaredPath,expectedTag,actualPath,backed,linked,foundTag,_distinct⟩
    obtain ⟨idx,ord,align⟩ := the_actual_scalar_fixture_has_only_its_one_original_candidate502 roster
    subst d
    have actual : [⟨0,0,0⟩][key.headArgument]? = some root := atArg
    have which : key.headArgument = 0 := by
      cases h : key.headArgument
      · rfl
      · simp [h] at actual
    rw [which] at actual atHead
    have rootExactly : root = ⟨0,0,0⟩ := (Option.some.inj actual).symm
    have patternExactly : pattern = openHead 20 9 8 := (Option.some.inj atHead).symm
    subst root
    subst pattern
    have code := Option.some.inj (translated.symm.trans declaredIntCode502)
    subst head
    have eq := (strBacked502 released key.equation).mp backed
    have sameSite := (scalarSupportAliasIsReflexive502 linked).trans (congrArg Equation.left eq.2)
    have expectedExactly : key.expected = .base .int := by
      rcases intPatternOnlyTwoProbeEnds502 declaredPath with ⟨empty,_⟩ | ⟨_,isInt⟩
      · subst path
        have same := emptyProbeKeepsVariable502 _ pendingScalarRowsNonVariable502 actualPath
        simp [sameSite,strRow494] at same
      · subst expected
        exact (Option.some.inj expectedTag).symm
    have foundExactly : key.found = .base .str := by
      rw [eq.2] at foundTag
      exact (Option.some.inj foundTag).symm
    refine ⟨eq.1,?_⟩
    cases key
    simp_all [strKey502,captureKey498,strRow494]
  · rintro ⟨rfl,rfl⟩
    exact real_released_scalar_field_is_a_positive_independent_source_clash502

def actualClashWire502 (released : Bool) : List (G06ConflictKey498 × List Nat) :=
  if released then [(strKey502,[0,77,1])] else []

theorem actual_scalar_stage_has_all_three_exact_G06_inputs_before_and_after_release502 (released : Bool) :
    G06SupportExact498 (strLedger502 released).backed (strLedger502 released).table ∧
    G06FrameInputExact498 (readSourceFrame502 (strLedger502 released)) (strLedger502 released).allowed ∧
    G06ConflictInputExact498 (strLedger502 released).backed
      (readClashReceipt502 (actualClashWire502 released)) (KnownClash502 (strLedger502 released)) := by
  refine ⟨independent_source_rows_supply_the_exact_G06_support_table502 _,
    the_original_frame_list_decoder_has_exact_independent_authority502 _,?_⟩
  apply shared_source_clashes_supply_the_legacy_positive_input_with_old_models502
    (this_nonempty_original_source_ledger_has_the_whole_model_part502 released)
  · intro key tok checked
    apply (scalar_probe_knowability_is_exactly_this_original_released_key502 ..).mpr
    cases released <;> simp_all [actualClashWire502,readClashReceipt502]
  · intro key known
    obtain ⟨rfl,rfl⟩ := (scalar_probe_knowability_is_exactly_this_original_released_key502 ..).mp known
    exact ⟨[0,77,1],by simp [readClashReceipt502,actualClashWire502]⟩

def runConcreteSourceClash502 (released : Bool) (key : G06ConflictKey498) (token : List Nat) : Bool :=
  let s := strLedger502 released
  checkG06ConcreteEnvelope499 fullStrProblem494 s.table (readSourceFrame502 s)
    (readClashReceipt502 (actualClashWire502 released))
    (.inr (.positiveMismatch key)) (.inr ⟨[],token⟩)

theorem original_G06_dispatcher_consumes_the_nonempty_certified_scalar_supply502 :
    runConcreteSourceClash502 false strKey502 [0,77,1] = false ∧
    runConcreteSourceClash502 true strKey502 [0,77,1] = true ∧
    runConcreteSourceClash502 true {strKey502 with originalSite := 2} [0,77,1] = false ∧
    runConcreteSourceClash502 true strKey502 [0,76,1] = false := by
  decide +kernel

theorem the_exact_scalar_inputs_deliver_actual_G06_evidence_in_each_old_fit502
    (m : I72.Model) (fit : Fits fullStrProblem494.old.state m) :
    G06OriginalModelEvidence498 m (strLedger502 true).allowed (.positiveMismatch strKey502) := by
  have exactInputs := actual_scalar_stage_has_all_three_exact_G06_inputs_before_and_after_release502 true
  exact (concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499
    exactInputs.1 exactInputs.2.1 exactInputs.2.2 (.positiveMismatch strKey502) ⟨[],[0,77,1]⟩
    original_G06_dispatcher_consumes_the_nonempty_certified_scalar_supply502.2.1).2 m fit

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502.ScalarFixture502
