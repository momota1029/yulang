import Yulang.GeneralDeclarativeI65I74G08ActualMaskedGuard520

set_option maxHeartbeats 48000000
set_option maxRecDepth 50000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (PendingCandidate AuthoredCandidate)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeWitnessClassifyVariance357 (DeclarationReady)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)

def pendingInspector520 : Declaration := ⟨94,7,[.app 707 []],[],[],[]⟩
def organicCapture520 : Declaration := ⟨95,7,[.var 130],[],[],[]⟩
def waitingBundle520 : InputBundle :=
  {openStructuralBundle519 with declarations := [pendingInspector520,organicCapture520]}
def waitingEnvironment520 := (prepare waitingBundle520).get (by decide +kernel)

def waitingCore520 : GeneralDeclarativeI65.State :=
  {openLowerDefinedCore519 with current :=
    {openLowerDefinedCore519.current with
      environment := waitingEnvironment520,
      ordinary := ⟨⟨[],[(10,11),(11,12)]⟩,signedOpenRows519⟩}}

def waitingRequest520 : I72.Request := ⟨[720],⟨7,[⟨10,11,12⟩],[]⟩⟩
def waitingProblem520 : FullProblem := liftProblem ⟨⟨waitingCore520,⟨fun _ _ _ _ => none⟩⟩,waitingRequest520⟩
def waitingSourceTable520 : Table := ⟨[],[(exactLowerRow520,721)],[]⟩

def waitingAttached520 : Attached waitingCore520.current.ordinary waitingSourceTable520 :=
  (attach _ _).get (by decide +kernel)

def waitingSourceLedger520 : SourceLedger502 waitingProblem520 where
  done := (· ∈ waitingSourceTable520.released)
  backed := support waitingAttached520
  table := waitingSourceTable520
  frames := []
  tableAttached := ⟨waitingAttached520⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff waitingAttached520 e).symm

def realPendingInspector520 : PendingCandidate waitingCore520 waitingRequest520 pendingInspector520 where
  index := 0
  arg := ⟨10,11,12⟩
  input := rfl
  head := .app 707 []
  source := rfl
  written := ⟨707,[],rfl⟩
  complete := (· ∈ waitingSourceTable520.released)
  authority := support waitingAttached520
  original := exactLowerRow520
  fromLower := alias_refl 10
  tag := .variant fixtureTag517
  structural := rfl
  appears := ⟨721,List.mem_cons_self,List.not_mem_nil⟩
  onlyPending := by
    intro o h
    cases o with
    | source =>
      change exactLowerRow520 ∈ [] at h
      cases h
    | output k =>
      change (exactLowerRow520,k) ∈ [(exactLowerRow520,721)] at h
      have same : k = 721 := congrArg Prod.snd (List.mem_singleton.mp h)
      subst k
      exact ⟨721,rfl,List.not_mem_nil⟩
  noIndependent := by
    rintro tag ⟨row,known,_link,_head⟩
    have empty := (visible_iff waitingAttached520 row).mp known
    change row ∈ [] at empty
    cases empty

theorem the_pending_checked_declaration_is_real520 :
    DeclarationReady (authoredRegistry waitingCore520.current) pendingInspector520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

theorem the_capture_checked_declaration_is_real520 :
    DeclarationReady (authoredRegistry waitingCore520.current) organicCapture520 :=
  GeneralDeclarativeWitnessModeDeclaration357.declaration_ready
    ((GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel)) (by decide +kernel)

def waitingChecked520 : CheckedTable waitingCore520.current :=
  ⟨[pendingInspector520,organicCapture520],fun d listed => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl
    · exact the_pending_checked_declaration_is_real520
    · exact the_capture_checked_declaration_is_real520⟩

/-- The second candidate captures the entire interval without needing
the unresolved head of the first candidate. This is an old authored
ordinary variable match, not a fabricated placeholder for a hit. -/
def independentlyMatchingCapture520 : AuthoredCandidate waitingCore520 waitingRequest520 organicCapture520 := by
  refine ⟨by decide +kernel,
    (GeneralDeclarativeWitnessModeCoverage357.declaration_exact ..).mp (by decide +kernel),
    the_capture_checked_declaration_is_real520.signature,
    .ordered (fun _ => ⟨10,11,12⟩) (.cons ?_ .nil)⟩
  refine .ordinary ⟨⟨.interval (by decide +kernel),.interval (by decide +kernel)⟩,
    .variable 130,rfl,.direct (.structural (.capture (.refl _) (.refl _)))⟩

def pendingOriginalInputs520 : OriginalAssessmentInput520 waitingProblem520 [] :=
  fun _ _ d _ =>
    if first : pendingInspector520 = d then
      some (.inl (.waiting (first ▸ realPendingInspector520)))
    else if second : organicCapture520 = d then
      some (.inl (.matched (.legacy (second ▸ independentlyMatchingCapture520))))
    else none

def pendingRealTape520 := readGuardedG08Roster520
  (readGuardedAssessment520 waitingSourceLedger520
    (requireOriginalLowersBeforeNewRivals520 waitingSourceLedger520 pendingOriginalInputs520))
  0 (visible485 waitingProblem520)

def pendingRealReceipt520 := produceOpenSignedReceipt519 waitingProblem520 waitingChecked520
  mixedOpenPositions519 openLowerDefinedRel519 outerPermission520

theorem a_real_unknown_and_real_independent_match_are_both_retained_in_the_nonpoint_roster520 :
    (pendingRealTape520.map fun t =>
      (t.summary.raw,t.summary.waiting,t.summary.positives.map (fun c => (c.visible,c.raw,c.decl.id)))) =
        some ([0,1],true,[(1,1,95)]) ∧
    (ResidualScope508.readNativeRival510 waitingCore520 waitingRequest520 pendingInspector520).isSome = false := by
  decide +kernel

theorem actual_waiting_does_not_elect_the_other_real_match_even_when_every_raw_visit_is_safe520 :
    (pendingRealReceipt520.bind fun (coords,receipt) =>
      readOpenSignedRoster519 waitingProblem520 waitingChecked520 mixedOpenPositions519
        openLowerDefinedRel519 coords outerPermission520 receipt) = some [(0,false),(1,false)] ∧
    (do
      let t ← pendingRealTape520
      let (coords,receipt) ← pendingRealReceipt520
      pure (electGuardedOpenRoster520 t waitingChecked520 mixedOpenPositions519
        openLowerDefinedRel519 coords outerPermission520 receipt).isSome) = some false := by
  decide +kernel

theorem an_actual_pending_candidate_shares_the_source_ledger_and_prohibits_advertising_lower_readiness520 :
    allOriginalLowersReady520 waitingSourceLedger520 = false :=
  a_real_waiting_candidate_in_the_same_ledger_rules_out_ready_negative_election520
    waitingSourceLedger520 pendingInspector520 realPendingInspector520 (fun _ yes => yes)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
