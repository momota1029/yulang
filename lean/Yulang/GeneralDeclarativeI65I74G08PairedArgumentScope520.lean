import Yulang.GeneralDeclarativeI65I74G08ActualPairedContract520

set_option maxHeartbeats 53000000
set_option maxRecDepth 51000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open G06Scope498 (captureKey498)
open CandidateTape485

theorem every_ready_paired_rival_cites_the_full_capture_at_its_actual_argument_and_never_a_reordered_one520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d} (r : ReadyPairedNegative520 s i ord d) :
    ∃ pattern arg,
      d.head[r.key.headArgument]? = some pattern ∧
      p.old.root.demand.arguments[r.key.headArgument]? = some arg ∧
      captureKey498 arg = r.key.originalArgument := by
  obtain ⟨other,pattern,arg,_,_,_,there,atHead,atArg,full,_,_,_,_,_,_,_,_⟩ := r.guarded.1
  have actual : OriginalRosterCell485 p r.key.index (r.key.ordinal,d) := by
    simpa only [r.coordinates.1,r.coordinates.2] using r.exactCell
  have same := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr there).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr actual)))
  change other = d at same
  subst other
  exact ⟨pattern,arg,atHead,atArg,full⟩

namespace Fixture
open RetainedFull445 (liftProblem)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)

def twoSiteIrrelevantHead520 : Declaration :=
  {literalPlainDecl518 with head := [.var 201,.var 202], requirements := [], associated := []}

def twoSiteRival520 : Declaration :=
  {nestedRivalDecl520 with head := .var 203 :: nestedRivalDecl520.head, associated := []}

def twoSiteScopeBundle520 : InputBundle :=
  {nestedClashBundle520 with
    roles := ⟨0,[⟨7,2,[]⟩,⟨8,0,[]⟩]⟩,
    declarations := [literalNullaryChildDecl518,twoSiteIrrelevantHead520,twoSiteRival520]}

def twoSiteScopeEnvironment520 := (prepare twoSiteScopeBundle520).get (by decide +kernel)
def twoSiteScopeRows520 : List Equation :=
  nestedBoundaryRows520 ++ [⟨50,.primitive .exactEmpty []⟩,⟨51,.primitive .exactEmpty []⟩,⟨52,.primitive .exactEmpty []⟩]

def twoSiteScopeCore520 : GeneralDeclarativeI65.State :=
  {nestedBoundaryCore520 with current := {nestedBoundaryCore520.current with
    environment := twoSiteScopeEnvironment520,
    ordinary := ⟨⟨[],[]⟩,twoSiteScopeRows520⟩}}

def twoSiteScopeRequest520 : I72.Request := ⟨[730],⟨7,[⟨50,51,52⟩,⟨10,11,12⟩],[]⟩⟩
def twoSiteScopeProblem520 : FullProblem :=
  liftProblem ⟨⟨twoSiteScopeCore520,⟨fun _ _ _ _ => none⟩⟩,twoSiteScopeRequest520⟩

def twoSiteScopeTable520 : Table := ⟨twoSiteScopeRows520,[],[]⟩
def twoSiteScopeAttached520 : Attached twoSiteScopeCore520.current.ordinary twoSiteScopeTable520 :=
  (attach _ _).get (by decide +kernel)
def twoSiteScopeLedger520 : SourceLedger502 twoSiteScopeProblem520 where
  done := (· ∈ twoSiteScopeTable520.released)
  backed := support twoSiteScopeAttached520
  table := twoSiteScopeTable520
  frames := []
  tableAttached := ⟨twoSiteScopeAttached520⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff twoSiteScopeAttached520 e).symm

theorem actual_second_argument_rival_is_still_at_physical_declaration_two520 :
    OriginalRosterCell485 twoSiteScopeProblem520 1 (2,twoSiteRival520) :=
  (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)

def checkedSecondArgumentClash520 : G06Scope498.G06ConflictKey498 :=
  {genuineNestedClashKey520 with headArgument := 1}

theorem the_real_second_argument_conflict_is_never_shifted_to_another_argument_or_a_point520 :
    (produceReadyPairedNegative520 twoSiteScopeLedger520 actual_second_argument_rival_is_still_at_physical_declaration_two520
      ).map (fun a => a.key) = some checkedSecondArgumentClash520 ∧
    (readReadyPairedNegative520 twoSiteScopeLedger520 actual_second_argument_rival_is_still_at_physical_declaration_two520
      {checkedSecondArgumentClash520 with headArgument := 0, originalArgument := (50,51,52)} []).isSome = false ∧
    (readReadyPairedNegative520 twoSiteScopeLedger520 actual_second_argument_rival_is_still_at_physical_declaration_two520
      {checkedSecondArgumentClash520 with originalArgument := (10,10,10)} []).isSome = false ∧
    (readReadyPairedNegative520 twoSiteScopeLedger520 actual_second_argument_rival_is_still_at_physical_declaration_two520
      {checkedSecondArgumentClash520 with originalArgument := (10,12,11)} []).isSome = false := by
  decide +kernel

open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)

theorem checked_two_argument_plain_lane520 :
    DeclarationReady (authoredRegistry twoSiteScopeCore520.current) twoSiteIrrelevantHead520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

theorem checked_two_argument_rival_lane520 :
    DeclarationReady (authoredRegistry twoSiteScopeCore520.current) twoSiteRival520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def twoSiteOriginalChecked520 : CheckedTable twoSiteScopeCore520.current :=
  ⟨[twoSiteIrrelevantHead520,twoSiteRival520],fun d member => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact checked_two_argument_plain_lane520
    · exact checked_two_argument_rival_lane520⟩

def twoSitePhysicalPositions520 : Positions 6 :=
  ⟨#v[⟨.logical 10,0⟩,⟨.logical 30,4⟩,⟨.rowPos 0 [],0⟩,⟨.rowPos 4 [],4⟩,
      ⟨.logical 50,6⟩,⟨.rowPos 6 [],6⟩],
    [.variant fixtureTag517,.exactEmpty],
    #v[singletonOriginalClass519 10,singletonOriginalClass519 30,
      singletonOriginalClass519 10,singletonOriginalClass519 30,
      singletonOriginalClass519 50,singletonOriginalClass519 50]⟩

def twoSiteAllowedRelation520 : List (Fin 6 × Fin 6) :=
  [(0,0),(0,2),(2,0),(2,2),(1,1),(1,3),(3,1),(3,3),(4,4),(4,5),(5,4),(5,5)]

def exactSecondTagVisitKey520 : CandidateVisitKey485 6 :=
  ⟨1,[(.tag fixtureTag517,[.variant])],[0,1]⟩

def secondArgumentAuthority520 (ord : Nat) (key : CandidateVisitKey485 6) : Bool :=
  decide (ord = 2 ∧ key = exactSecondTagVisitKey520)

def originalTwoArgumentSignedReceipt520 :=
  produceOpenSignedReceipt519 twoSiteScopeProblem520 twoSiteOriginalChecked520 twoSitePhysicalPositions520
    twoSiteAllowedRelation520 secondArgumentAuthority520

theorem real_two_argument_signed_compiler_keeps_the_reversed_physical_root_order_and_nonzero_visit_index520 :
    (originalTwoArgumentSignedReceipt520.map fun (coords,receipt) =>
      (coords.map Fin.val,receipt.authoredTape.map fun r => (r.1,r.2.paths.map candidateVisitKey485))) =
        some ([4,0],[(1,[]),(2,[exactSecondTagVisitKey520])]) ∧
    (originalTwoArgumentSignedReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 twoSiteScopeProblem520 twoSiteOriginalChecked520 twoSitePhysicalPositions520
        twoSiteAllowedRelation520 coords secondArgumentAuthority520 receipt) = some [(1,false),(2,false)] := by
  decide +kernel

def shiftedOriginalArgumentWire520 (receipt : G05SignedReceipt489 6) : G05SignedReceipt489 6 :=
  {receipt with authoredTape := receipt.authoredTape.map fun e =>
    (e.1,{e.2 with paths := e.2.paths.map fun w => {w with headArgument := 0}})}

theorem even_with_a_valid_second_argument_conflict_the_verifier_rejects_a_first_argument_visit_or_swapped_roots520 :
    (originalTwoArgumentSignedReceipt520.map fun (coords,receipt) =>
      (readOpenSignedRoster519 twoSiteScopeProblem520 twoSiteOriginalChecked520 twoSitePhysicalPositions520
        twoSiteAllowedRelation520 coords secondArgumentAuthority520 (shiftedOriginalArgumentWire520 receipt)).isSome) =
      some false ∧
    (originalTwoArgumentSignedReceipt520.map fun (coords,receipt) =>
      (readOpenSignedRoster519 twoSiteScopeProblem520 twoSiteOriginalChecked520 twoSitePhysicalPositions520
        twoSiteAllowedRelation520 coords.reverse secondArgumentAuthority520 receipt).isSome) = some false := by
  decide +kernel

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
