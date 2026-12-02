import Yulang.GeneralDeclarativeI65I74I112JointFixture572
import Yulang.GeneralDeclarativeI65I74I112NativeDepth572
import Yulang.GeneralDeclarativeI65I74G20ActualThree534
import Yulang.GeneralDeclarativeI65I74G20ActualThreeLevelCertificate550

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 22000

/-! The full declared G20 entrance with three original nested
constructor levels. C534 used an unclassified legacy invariant outer.
Here the same invariant parameter mode is computed from an authored
negative-and-positive occurrence, not relabeled in the certificate. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.NestedFixture
open GeneralDeclarativeI65 (SourceHead DeepRead DeepArguments DeepArgument Binding ValueBind
  B6OccurrenceAtlas401 B6MixedRhs401 NamedMixedOutput401 ModeWindow DeclaredComparison
  AuthoredCandidate CandidateTape visible)
open GeneralDeclarationPatterns (normalize)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile lookup)
open GeneralDeclarativeWitnessSparseIntervals357 (Compiled)
open GeneralDeclarativeWitnessModeCoverage357 (declaration_exact)
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open CommonRecursiveNominalIntervals (Endpoint admit_context_exact)
open Yulang.I107FixedGoals550
open NestedInvariant440 (inv)
open Yulang.G20OriginalEnd534.ActualThree (modes facts raw pat asked gap endpoint baseWindow midWindow
  loSlot hiSlot bindAt leaves middleCov innerContra wholeComparison operand)

def authoredNestedSource572 : Source 4 3 0 :=
  ⟨[⟨20,[(.value,0)]⟩,⟨42,[(.value,1)]⟩,⟨21,[(.value,2)]⟩,⟨90,[]⟩],
    fun i => match i.val with
      | 0 => .parameter 0
      | 1 => .arrow (.inr 1) .empty (.inl 3) .empty
      | 2 => .arrow (.inr 2) .empty (.inr 2) .empty
      | _ => .base .int,
    fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 2⟩

def nestedOut572 : GeneralDeclarations.Equation := ⟨86,76,.app 50 []⟩
def nestedDecl572 : Declaration := ⟨990,91,[pat],[],[nestedOut572],[]⟩

def nestedBundle572 : InputBundle :=
  let rows : List Row := [⟨20,some ⟨[.type],20⟩,.unclassified⟩,
    ⟨21,some ⟨[.type],21⟩,.unclassified⟩,⟨42,some ⟨[.type],42⟩,.unclassified⟩,
    ⟨50,some ⟨[],50⟩,.primitive (.scalar .int)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨1,[⟨91,1,[(76,none)]⟩]⟩,[nestedDecl572]⟩

def nestedEnvOpt572 : Option Environment := do
  let graph ← compile authoredNestedSource572
  let book ← GeneralSourceMetadataBareBundle291.compile nestedBundle572
  pure ⟨4,3,0,authoredNestedSource572,graph,book⟩

def nestedEnv572 : Environment := nestedEnvOpt572.get (by decide +kernel)
def nestedRequest572 : Request := ⟨[400],⟨91,[asked],[⟨76,35⟩]⟩⟩
def nestedCore572 : GeneralDeclarativeI65.State :=
  ⟨⟨nestedEnv572,raw,[]⟩,modes,[⟨1,nestedRequest572.occurrence,endpoint false⟩,
    ⟨2,nestedRequest572.occurrence,endpoint true⟩],[]⟩

/-- The typed mode for 21 comes from the source graph, while the two
inner modes remain covariant and contravariant before context. -/
theorem actual_three_modes_come_from_the_authored_source572 :
    ((compile authoredNestedSource572).bind fun g => lookup g 21) = some [inv] ∧
    ((compile authoredNestedSource572).bind fun g => lookup g 20) = some [middleCov] ∧
    ((compile authoredNestedSource572).bind fun g => lookup g 42) = some [innerContra] := by
  decide +kernel

def nestedComparison572 :
    DeclaredComparison nestedEnv572 raw modes false (endpoint false) (endpoint true) := by
  let compiled : Compiled nestedEnv572 modes false (endpoint false) (endpoint true) :=
    (GeneralDeclarativeWitnessSparseIntervals357.compile nestedEnv572 modes false
      (endpoint false) (endpoint true)).get (by decide +kernel)
  exact ⟨compiled.authority,(admit_context_exact ..).mp (by decide +kernel),
    (admit_context_exact ..).mp (by decide +kernel),wholeComparison⟩

def nestedWindow572 : ModeWindow nestedCore572 asked pat :=
  ⟨⟨1,nestedRequest572.occurrence,endpoint false⟩,⟨2,nestedRequest572.occurrence,endpoint true⟩,
    .direct,.direct,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
    21,[.app 20 [.app 42 [.var 8]]],rfl,_,_,rfl,rfl,nestedComparison572⟩

def authoredUse572 (key : Nat) (h : (readUse nestedEnv572 key 1).isSome = true) : Use nestedEnv572 key 1 :=
  (readUse nestedEnv572 key 1).get h

private theorem binder572 (b : Bool) : ValueBind nestedCore572 gap (.var (loSlot b)) (.var (hiSlot b)) := by
  cases b <;> exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def innerRead572 (i j : Bool) : DeepRead nestedCore572 (fun _ => gap) true (.app 42 [.var 8])
    (baseWindow i) (baseWindow j) [bindAt i,bindAt j] :=
  .nominal (params := [innerContra]) (authoredUse572 42 (by decide +kernel)) rfl rfl
    (.cons (current := [bindAt i,bindAt j]) (later := [])
      (.invariantValue (left := [bindAt i]) (right := [bindAt j]) (.bind (binder572 i)) (.bind (binder572 j))) .nil)

def middleRead572 (i j : Bool) :
    DeepRead nestedCore572 (fun _ => gap) true (.app 20 [.app 42 [.var 8]])
      (midWindow i) (midWindow j) (leaves i ++ leaves j) :=
  .nominal (params := [middleCov]) (authoredUse572 20 (by decide +kernel)) rfl rfl
    (.cons (current := leaves i ++ leaves j) (later := [])
      (.invariantValue (left := leaves i) (right := leaves j) (innerRead572 i i) (innerRead572 j j)) .nil)

def outerRead572 : DeepRead nestedCore572 (fun _ => gap) false pat (endpoint false) (endpoint true)
    ((leaves false ++ leaves false) ++ (leaves true ++ leaves true)) :=
  .nominal (params := [inv]) (authoredUse572 21 (by decide +kernel)) rfl rfl
    (.cons (current := (leaves false ++ leaves false) ++ (leaves true ++ leaves true)) (later := [])
      (.invariantValue (left := leaves false ++ leaves false) (right := leaves true ++ leaves true)
        (middleRead572 false false) (middleRead572 true true)) .nil)

def nestedHead572 : SourceHead nestedCore572 nestedRequest572 nestedDecl572 :=
  .ordered (fun _ => gap) (.cons (.declared nestedWindow572 outerRead572) .nil)

def nestedFrame572 : AuthoredBodyFrame393 nestedCore572 nestedRequest572 :=
  ⟨0,nestedDecl572,rfl,List.mem_cons_self,⟨fun _ _ => asked,fun _ _ => 35⟩,fun _ => gap⟩

def nestedInt572 : Use nestedEnv572 50 0 := (readUse nestedEnv572 50 0).get (by decide +kernel)
def nestedPlan572 : B6MixedRhs401 nestedCore572 false (normalize (bodyPattern (.explicit nestedOut572))) :=
  .scalar 50 .int nestedInt572 rfl

def nestedAtlas572 : B6OccurrenceAtlas401 nestedCore572 := ⟨fun q o i body =>
  if q.occurrence == nestedRequest572.occurrence && o == 0 && i.val == 0 then
    if h : body = .explicit nestedOut572 then some (h.symm ▸ nestedPlan572) else none
  else none⟩
def nestedState572 : I72.State := ⟨nestedCore572,nestedAtlas572⟩
def nestedProblem572 : Checker408.Problem := ⟨nestedState572,nestedRequest572⟩

def nestedOutput572 (i : Fin nestedRequest572.demand.outputs.length) :
    NamedMixedOutput401 nestedAtlas572 nestedFrame572 i := by
  have h : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  have eq := Fin.eq_of_val_eq (show i.val = (⟨0,by decide⟩ : Fin nestedRequest572.demand.outputs.length).val from h)
  cases eq
  exact ⟨.explicit nestedOut572,.explicit nestedOut572 List.mem_cons_self rfl,nestedPlan572,rfl,
    .scalar 50 .int nestedInt572 rfl,rfl⟩

def nestedEvent572 : Event nestedState572 nestedRequest572 := ⟨nestedFrame572,nestedHead572,nestedOutput572⟩

theorem nestedRootSafe572 : ¬ RootCycle nestedState572 nestedRequest572 := by
  intro bad
  have no : OpenTail414.checkRawDemandCycle496 raw nestedRequest572.demand = false := by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((OpenTail414.check_raw_demand_cycle_exact496 ..).mpr bad))

def nestedCandidate572 : AuthoredCandidate nestedCore572 nestedRequest572 nestedDecl572 :=
  ⟨List.mem_cons_self,(declaration_exact ..).mp (by decide +kernel),
    GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),nestedHead572⟩
def nestedRoster572 : CandidateTape nestedCore572 nestedRequest572 (visible nestedCore572 nestedRequest572) :=
  .next (.matched nestedCandidate572) .nil

def nestedElected572 : Elected JointFixture.sourceRule572 nestedProblem572 where
  chosen := nestedEvent572
  visibleOrdinal := 0
  visibleAt := rfl
  tree := .selected 990 []
  trace := .selected nestedEvent572 nestedRootSafe572
    ⟨rfl,nestedRoster572,⟨nestedRootSafe572,rfl,rfl⟩,nestedCandidate572,.here _ _,rfl⟩ .nil .nil
  dictionary := .node 990 []
  summary := .selected .nil (.selected rfl)

/-- This exact state has no ordinary structural equations. The
original physical nominal children are the only strict graph steps. -/
def nestedK2572 : PositiveK2Boundary nestedCore572 where
  extraOriginal := fun _ _ => False
  extraOrdinary := fun _ _ no => no.elim
  check := fun
    | .nominal key _ => decide (key = 21)
    | .ordinary _ => false
  noReturn := fun x _ m _ => no_strict_cycle_in_finite_native_only_graph572 modes m.assignment x

def nestedReport572 : Checker408.Result :=
  ⟨.selected 990 [],.selected (.node 990 []),
    [⟨[400],0,0,⟨76,35⟩,.explicit nestedOut572,.node 5 [50,0] []⟩]⟩

def nestedTree572 : G20Tree :=
  .nominal 21 [(⟨0,inv⟩,[ThreeLevel.mid20 false false,ThreeLevel.mid20 false true,
    ThreeLevel.mid20 true false,ThreeLevel.mid20 true true])]

def wholeNestedWindow572 : G20WindowCell := ⟨0,0,1,nestedTree572⟩

theorem three_declared_levels_replay_all_real_crossings_and_the_original_result572 :
    checkElectedG20Whole572 nestedElected572 nestedK2572 originalOrdinaryFacts20
      nestedReport572 [wholeNestedWindow572] = true := by decide +kernel

theorem nested_same_inputs_reject_a_forged_report_or_a_missing_crossing572 :
    checkElectedG20Whole572 nestedElected572 nestedK2572 originalOrdinaryFacts20
      {nestedReport572 with writes := []} [wholeNestedWindow572] = false ∧
    checkElectedG20Whole572 nestedElected572 nestedK2572 originalOrdinaryFacts20 nestedReport572
      [⟨0,0,1,.nominal 21 [(⟨0,inv⟩,[ThreeLevel.mid20 false false,ThreeLevel.missingCross20,
        ThreeLevel.mid20 true false,ThreeLevel.mid20 true true]) ]⟩] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.NestedFixture
