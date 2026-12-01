import Yulang.GeneralDeclarativeI65I74G19TernaryClass533

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000
namespace Yulang.MergedChild533.TernaryLiteral
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72
open GeneralDeclarativeI65.I72.MergedAmbiguity522
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65.I72.CandidateTape485 (visible485 PreElection485)
open GeneralDeclarativeI65.I72.WholeMerge517 (PositiveOriginalCandidate518)
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeWitnessDeclaredState357 (point authoredRegistry)
open GeneralDeclarativeHead320 (Read)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeWitnessSignature349 (checked_signature)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarations (Declaration)

def sourceLedgerTable : Table := ⟨[],[],[]⟩
def sourceAttachment (b : Bool) : Attached (core b).current.ordinary sourceLedgerTable :=
  ⟨fun _ h => (List.not_mem_nil h).elim,fun _ h => (List.not_mem_nil h).elim⟩

def sourceLedger (b : Bool) : SourceLedger502 (actualClass b).headProblem where
  done := (· ∈ sourceLedgerTable.released)
  backed := support (sourceAttachment b)
  table := sourceLedgerTable
  frames := []
  tableAttached := ⟨sourceAttachment b⟩
  released := by intro _ _; rfl
  visible := fun row => (visible_iff (sourceAttachment b) row).symm

private theorem fitsLiteralVariable (b : Bool) (name slot : Nat) (atArg : sourceInput name = point slot) :
    DeepHead (core b) sourceInput (point slot) (.var name) := by
  have read : Read (core b).current.ordinary sourceInput .actual slot (.variable name) := by
    apply Read.capture
    · rw [atArg]; exact Bound.refl _
    · rw [atArg]; exact Bound.refl _
  exact .ordinary ⟨⟨.refl _,.refl _⟩,.variable name,rfl,.direct (.structural read)⟩

def firstTypedHead (b : Bool) :
    SourceHead (core b) (actualClass b).headProblem.root firstCandidate := by
  cases b <;>
    exact .ordered sourceInput (.cons (fitsLiteralVariable _ 8 11 rfl)
      (.cons (fitsLiteralVariable _ 9 22 rfl) (.cons (fitsLiteralVariable _ 10 33 rfl) .nil)))

def secondTypedHead :
    SourceHead (core true) (actualClass true).headProblem.root rivalCandidate :=
  .ordered sourceInput (.cons (fitsLiteralVariable true 8 11 rfl)
    (.cons (fitsLiteralVariable true 9 22 rfl) (.cons (fitsLiteralVariable true 10 33 rfl) .nil)))

def firstMatch (b : Bool) : AuthoredCandidate (core b) (actualClass b).headProblem.root firstCandidate :=
  ⟨by cases b
      · change firstCandidate ∈ [firstCandidate]
        simp
      · change firstCandidate ∈ [firstCandidate,rivalCandidate]
        simp,
    by apply (GeneralDeclarativeWitnessModeCoverage357.declaration_exact _ _).mp
       cases b <;> decide +kernel,
    checked_signature (by cases b <;> decide +kernel),firstTypedHead b⟩

def secondMatch : AuthoredCandidate (core true) (actualClass true).headProblem.root rivalCandidate :=
  ⟨by
     change rivalCandidate ∈ [firstCandidate,rivalCandidate]
     simp,
    (GeneralDeclarativeWitnessModeCoverage357.declaration_exact _ _).mp (by decide +kernel),
    checked_signature (by decide +kernel),secondTypedHead⟩

def singleRoster : G09Roster522 (sourceLedger false) 0 (visible485 (actualClass false).headProblem) :=
  .cons (raw := 1) ⟨rfl,rfl,rfl⟩ (.originalMatch (.legacy (firstMatch false))) .nil

def twoRoster : G09Roster522 (sourceLedger true) 0 (visible485 (actualClass true).headProblem) :=
  .cons (raw := 1) ⟨rfl,rfl,rfl⟩ (.originalMatch (.legacy (firstMatch true)))
    (.cons (raw := 2) ⟨rfl,rfl,rfl⟩ (.originalMatch (.legacy secondMatch)) .nil)

def singleReport : ClassReport533 :=
  exactClassReport533 (actualClass false) singleRoster .stableFileEnd (some (.allSafe [1])) true

def twoReport : ClassReport533 :=
  exactClassReport533 (actualClass true) twoRoster .stableFileEnd (some (.allSafe [1,2])) true

theorem two_actual_ternary_head_matches_remain_distinct_despite_the_compiled_conflict533 :
    singleRoster.matchIds = [41] ∧ twoRoster.matchIds = [41,42] ∧
    singleRoster.waiting = false ∧ twoRoster.waiting = false ∧
    ClassConflict533 (actualClass false) ∧ ClassConflict533 (actualClass true) := by
  exact ⟨rfl,rfl,rfl,rfl,exactly_the_compiler_emitted_named_rows_conflict_in_every_fitting_model533 false,
    exactly_the_compiler_emitted_named_rows_conflict_in_every_fitting_model533 true⟩

theorem actual_ternary_report_refuses_one_head_and_preserves_real_two_head_ambiguity533 :
    singleReport.result = .mergedChildConflict ∧ twoReport.result = .ambiguous [41,42] ∧
    checkMergedClass533 (actualClass false) singleRoster .stableFileEnd (some (.allSafe [1])) true singleReport = true ∧
    checkMergedClass533 (actualClass true) twoRoster .stableFileEnd (some (.allSafe [1,2])) true twoReport = true :=
  by decide +kernel

end Yulang.MergedChild533.TernaryLiteral
