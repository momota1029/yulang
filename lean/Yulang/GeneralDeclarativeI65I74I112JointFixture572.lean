import Yulang.GeneralDeclarativeI65I74I112Whole572
import Yulang.GeneralDeclarativeI65I74I112RowRoot572
import Yulang.GeneralDeclarativeI65I74G21ActualTypedMixedSource550
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496
import Yulang.GeneralDeclarativeI65I74G20ProofTreeSound550

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

/-! A second, distinct I-112 fixture. Here the row is genuinely
covariant, but every value position is unused. Unlike the invariant
scalar fixture, this real written head lies in the old named carrier.
It nevertheless exercises a nonempty declared window and a typed write. -/
namespace Yulang.GeneralDeclarativeI65.I72.I112Repair571.JointFixture
open GeneralDeclarativeI65 (SourceHead DeepRead DeepHead DeepArguments DeepArgument Binding
  RowBind B6OccurrenceAtlas401 B6MixedRhs401 NamedMixedOutput401 frameWhereKids400
  ModeWindow Compare DeclaredComparison AuthoredCandidate CandidateTape TapedMatch Stores visible)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessConstructorModes357 (Environment Use readUse)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile lookup)
open GeneralDeclarativeWitnessSparseIntervals357 (Compiled)
open GeneralDeclarativeWitnessModeCoverage357 (pattern_exact declaration_exact)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (Row)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDictionaryAssociatedProvenance (Body)
open GeneralDeclarativeOutputs320 (bodyPattern)
open GeneralDeclarativeWhere319 (Capture)
open Yulang.G21OriginalKind535 (Site OriginalKindWire OriginalKindInput intArgument)
open Yulang.G21OriginalKind535.Fixture (row val rowCov valueUnused rowUnused)
open Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Parameter Registry)
open CommonRecursiveNominalIntervals (Endpoint admit_context_exact)
open PresenceNormalForm (Atom)

def parameters572 : List Parameter := [rowCov,valueUnused,rowUnused]
def source572 : Source 2 1 2 :=
  ⟨[⟨9,[(.row,1),(.value,0),(.row,2)]⟩],
    fun i => if i.val = 0 then .arrow (.inl 1) .empty (.inl 1) (.var 0) else .base .unit,
    fun i => if i.val = 1 then 0 else 1⟩

def written572 : Pattern := .app 9 [.var 6,.app 20 [],.var 11]
def output572 : GeneralDeclarations.Equation := ⟨85,76,.app 20 []⟩
def declaration572 : Declaration := ⟨81,7,[written572],[],[output572],[]⟩

def bundle572 : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[.row,.type,.row],9⟩,.unclassified⟩,
    ⟨20,some ⟨[],20⟩,.primitive (.scalar .int)⟩,
    ⟨21,some ⟨[],21⟩,.primitive (.scalar .bool)⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[(76,none)]⟩]⟩,[declaration572]⟩

def envOpt572 : Option Environment := do
  let graph ← compile source572
  let book ← GeneralSourceMetadataBareBundle291.compile bundle572
  pure ⟨2,1,2,source572,graph,book⟩

def env572 : Environment := envOpt572.get (by decide +kernel)
def table572 : Registry := List.replicate 9 [] ++ [parameters572]
def lower572 : Endpoint Nat := .nominal 9 [row 5,intArgument,row 12]
def upper572 : Endpoint Nat := .nominal 9 [row 7,intArgument,row 15]
def arg572 : Capture := ⟨1,3,2⟩
def request572 : Request := ⟨[541],⟨7,[arg572],[⟨76,89⟩]⟩⟩
def originLo572 : GeneralDeclarativeI65.Origin := ⟨1,request572.occurrence,lower572⟩
def originHi572 : GeneralDeclarativeI65.Origin := ⟨2,request572.occurrence,upper572⟩

def sourceFacts572 : List (Atom Nat) :=
  [.rowLe (.var 5) (.var 7),.rowLe (.var 5) (.var 5),.rowLe (.var 7) (.var 7)]

def core572 : GeneralDeclarativeI65.State :=
  ⟨⟨env572,⟨⟨sourceFacts572,[]⟩,[]⟩,[]⟩,table572,[originLo572,originHi572],[]⟩

theorem original_graph_really_has_a_used_row572 :
    ((compile source572).bind fun g => lookup g 9) = some parameters572 := by
  decide +kernel

def actualComparison572 : DeclaredComparison env572 core572.current.ordinary table572 false lower572 upper572 := by
  let compiled : Compiled env572 table572 false lower572 upper572 :=
    (GeneralDeclarativeWitnessSparseIntervals357.compile env572 table572 false lower572 upper572).get
      (by decide +kernel)
  refine ⟨compiled.authority,(admit_context_exact ..).mp (by decide +kernel),
    (admit_context_exact ..).mp (by decide +kernel),.nominal (show table572[9]? = some parameters572 from rfl) ?_⟩
  exact .cons (.covariantRow (show sourceFacts572[0] ∈ sourceFacts572 from List.mem_cons_self))
    (.cons (.unusedValue _ _) (.cons (.unusedRow _ _) .nil))

def window572 : ModeWindow core572 arg572 written572 :=
  ⟨originLo572,originHi572,.direct,.direct,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,
    9,[.var 6,.app 20 [],.var 11],rfl,_,_,rfl,rfl,actualComparison572⟩

def input572 (_ : Nat) : Capture := ⟨5,6,7⟩
def outerUse572 : Use env572 9 3 := (readUse env572 9 3).get (by decide +kernel)
def intUse572 : Use env572 20 0 := (readUse env572 20 0).get (by decide +kernel)

private theorem capturesRow572 : RowBind core572 (input572 6) (.var 5) (.var 7) :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def deep572 : DeepRead core572 input572 false written572 lower572 upper572 [.row 6 (.var 5) (.var 7)] := by
  refine .nominal (params := parameters572) outerUse572 rfl rfl ?_
  have i : DeepArgument core572 input572 false valueUnused (.app 20 []) intArgument intArgument [] := by
    apply DeepArgument.unusedValue
    change Nonempty (Use env572 20 0) ∧ True
    exact ⟨⟨intUse572⟩,trivial⟩
  have r : DeepArgument core572 input572 false rowUnused (.var 11) (row 12) (row 15) [] :=
    .unusedRow (show True from trivial)
  exact .cons (context := false) (parameter := rowCov) (.covariantRow capturesRow572)
    (.cons (context := false) (parameter := valueUnused) i (.cons (context := false) (parameter := rowUnused) r .nil))

def head572 : SourceHead core572 request572 declaration572 :=
  .ordered input572 (.cons (.declared window572 deep572) .nil)

def frame572 : AuthoredBodyFrame393 core572 request572 :=
  ⟨0,declaration572,rfl,List.mem_cons_self,⟨fun _ _ => arg572,fun _ _ => 89⟩,input572⟩

def plan572 : B6MixedRhs401 core572 false (normalize (bodyPattern (.explicit output572))) :=
  .scalar 20 .int intUse572 rfl

def atlas572 : B6OccurrenceAtlas401 core572 := ⟨fun q ordinal i body =>
  if q.occurrence == request572.occurrence && ordinal == 0 && i.val == 0 then
    if h : body = .explicit output572 then some (h.symm ▸ plan572) else none
  else none⟩

def state572 : I72.State := ⟨core572,atlas572⟩
def problem572 : Checker408.Problem := ⟨state572,request572⟩

def outputAt572 (i : Fin request572.demand.outputs.length) :
    NamedMixedOutput401 atlas572 frame572 i := by
  have h : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  have eq := Fin.eq_of_val_eq (show i.val = (⟨0,by decide⟩ : Fin request572.demand.outputs.length).val from h)
  cases eq
  exact ⟨.explicit output572,.explicit output572 List.mem_cons_self rfl,plan572,rfl,
    .scalar 20 .int intUse572 rfl,rfl⟩

def event572 : Event state572 request572 := ⟨frame572,head572,outputAt572⟩

theorem sourceRootSafe572 : ¬ RootCycle state572 request572 := by
  intro bad
  have no : OpenTail414.checkRawDemandCycle496 core572.current.ordinary request572.demand = false := by decide +kernel
  exact Bool.noConfusion (no.symm.trans ((OpenTail414.check_raw_demand_cycle_exact496 ..).mpr bad))

def candidate572 : AuthoredCandidate core572 request572 declaration572 :=
  ⟨List.mem_cons_self,
    (declaration_exact ..).mp (by decide +kernel),
    GeneralDeclarativeWitnessSignature349.checked_signature (by decide +kernel),
    head572⟩

def roster572 : CandidateTape core572 request572 (visible core572 request572) := .next (.matched candidate572) .nil

/-- This fixture's local named election rule requires a complete
independent candidate tape and that its stored witness be the same as
the event's head, not just a match on the numeric declaration id. -/
def sourceRule572 : SourcePrimitives where
  elected := fun s q event needs =>
    needs = [] ∧ ∃ tape : CandidateTape s.core q (visible s.core q),
      TapedMatch s.core q tape event.frame.decl ∧
      ∃ c : AuthoredCandidate s.core q event.frame.decl, Stores tape c ∧ c.head = event.head
  other := fun _ _ _ _ => False

def chosen572 : Elected sourceRule572 problem572 where
  chosen := event572
  visibleOrdinal := 0
  visibleAt := rfl
  tree := .selected 81 []
  trace := .selected event572 sourceRootSafe572
    ⟨rfl,roster572,⟨sourceRootSafe572,rfl,rfl⟩,candidate572,.here _ _,rfl⟩ .nil .nil
  dictionary := .node 81 []
  summary := .selected .nil (.selected rfl)

def boundary572 : PositiveK2Boundary core572 :=
  noUsedValueBoundary572 core572 (fun _ _ => False) (fun _ _ f => f.elim)
    9 parameters572 rfl (by
      intro p hp kind
      simp only [parameters572,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl
      · cases kind
      · rfl
      · cases kind)

def actualCell572 : G21Cell :=
  ⟨⟨0,0,1,[⟨0,rowCov⟩,⟨1,valueUnused⟩,⟨2,rowUnused⟩]⟩,[[6,0],[1],[0]]⟩

def expected572 : Checker408.Result :=
  ⟨.selected 81 [],.selected (.node 81 []),
    [⟨[541],0,0,⟨76,89⟩,.explicit output572,.node 5 [20,0] []⟩]⟩

theorem live_original_row_whole_accepts_the_typed_write572 :
    checkElectedG21Whole572 chosen572 boundary572 expected572 [actualCell572] = true := by
  decide +kernel

theorem same_whole_rejects_only_write_deletion_and_incomplete_raw_roster572 :
    checkElectedG21Whole572 chosen572 boundary572 {expected572 with writes := []} [actualCell572] = false ∧
    checkElectedG21Whole572 chosen572 boundary572 expected572 [] = false ∧
    checkElectedG21Whole572 chosen572 boundary572 expected572
      [{actualCell572 with payloads := [[11,0],[1],[0]]}] = false := by
  decide +kernel

/-- The two physical row endpoints differ in a real fitting old state. -/
def model572 : GeneralDeclarativeI65.Model :=
  ⟨fun n => (.base .int,if n = 7 then Yulang.G21OriginalKind535.Actual.effect else Common.rowEmpty),
    fun _ => none,fun n => if n = 1 then some lower572 else if n = 2 then some upper572 else none⟩

theorem the_same_original_state_really_fits_distinct_row_endpoints572 :
    GeneralDeclarativeI65.Fits core572 model572 ∧
    ¬ Common.rowLe (model572.assignment 7).2 (model572.assignment 5).2 ∧
    model572.nativeSyntax 3 = none := by
  refine ⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_,rfl⟩
  · intro a h
    change a ∈ sourceFacts572 at h
    simp only [sourceFacts572,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · intro _ impossible; exact impossible.elim
    · intro _ yes; exact yes
    · intro _ yes; exact yes
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro a h
    change a ∈ [originLo572,originHi572] at h
    rcases List.mem_cons.mp h with rfl|h
    · rfl
    · cases List.mem_singleton.mp h; rfl
  · intro backwards
    exact backwards (56,[1,-2]) rfl

def authoredRowLeaf572 (s : GeneralDeclarativeI65.State) :
    CommonRecursiveNominalIntervals.Obligation Nat → List Nat → Prop
  | .row a b,[i] => s.current.ordinary.normal.ordinary[i]? = some (.rowLe a b)
  | _,_ => False

def checkAuthoredRowLeaf572 (s : GeneralDeclarativeI65.State) :
    CommonRecursiveNominalIntervals.Obligation Nat → List Nat → Bool
  | .row a b,[i] => decide (s.current.ordinary.normal.ordinary[i]? = some (.rowLe a b))
  | _,_ => false

def rowOnlySupply572 : G20OrdinarySupply where
  leaf := authoredRowLeaf572
  test := checkAuthoredRowLeaf572
  exact := by
    intro s ob wire
    cases wire with
    | nil => cases ob <;> simp [checkAuthoredRowLeaf572,authoredRowLeaf572]
    | cons _ rest =>
      cases rest <;> cases ob <;> simp [checkAuthoredRowLeaf572,authoredRowLeaf572]
  valueMeaning := by
    intro s a b wire no
    cases wire <;> cases no
  rowMeaning := by
    intro s a b wire has m fit
    cases wire with
    | nil => cases has
    | cons i rest =>
      cases rest with
      | cons _ _ => cases has
      | nil => exact fit.1.1.1.1 _ (List.mem_of_getElem? has)

def expectedWindow572 : G20WindowCell :=
  ⟨0,0,1,.nominal 9 [(⟨0,rowCov⟩,[.rowLeaf [0]]),(⟨1,valueUnused⟩,[]),(⟨2,rowUnused⟩,[])]⟩

theorem same_election_reaches_G20_and_G21_whole_checkers572 :
    checkElectedG20Whole572 chosen572 boundary572 rowOnlySupply572 expected572 [expectedWindow572] = true ∧
    checkElectedG21Whole572 chosen572 boundary572 expected572 [actualCell572] = true ∧
    checkElectedG20Whole572 chosen572 boundary572 rowOnlySupply572 {expected572 with writes := []} [expectedWindow572] = false ∧
    checkElectedG21Whole572 chosen572 boundary572 {expected572 with writes := []} [actualCell572] = false := by
  decide +kernel

theorem wrong_original_row_fact_fails_G20_even_with_an_exact_report572 :
    checkElectedG20Whole572 chosen572 boundary572 rowOnlySupply572 expected572
      [{expectedWindow572 with root := (.nominal 9
        [(⟨0,rowCov⟩,[.rowLeaf [1]]),(⟨1,valueUnused⟩,[]),(⟨2,rowUnused⟩,[])] )}] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.I112Repair571.JointFixture
