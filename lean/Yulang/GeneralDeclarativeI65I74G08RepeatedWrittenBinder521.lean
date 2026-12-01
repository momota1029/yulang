import Yulang.GeneralDeclarativeI65I74G08NormalizedActualBody521

set_option maxHeartbeats 57000000
set_option maxRecDepth 47000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture

open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWitnessCoverageFixture357 (prepare)
open GeneralDeclarationPatterns (normalize)

def sameWrittenBinderTree521 : PlainTagTree517 :=
  .merge (.binder 101) (.merge (.binder 101) (.binder 101))
def repeatedDecl521 : GeneralDeclarations.Declaration :=
  {literalPlainDecl518 with head := [authoredPlainTagTree517 fixtureTag517 sameWrittenBinderTree521]}

def repeatedEnv521 :=
  (prepare {literalPlainBundle518 with declarations := [literalNullaryChildDecl518,repeatedDecl521]}).get
    (by decide +kernel)
def repeatedCore521 : GeneralDeclarativeI65.State :=
  {normalizedPlainCore521 with current := {normalizedPlainCore521.current with environment := repeatedEnv521}}
def repeatedState521 : I72.State := ⟨repeatedCore521,⟨fun _ _ _ _ => none⟩⟩
def repeatedProblem521 : FullProblem := liftProblem ⟨repeatedState521,literalPlainRequest518⟩

def repeatedLedger521 : SourceLedger502 repeatedProblem521 where
  done := (normalizedPlainLedger521 true).done
  backed := (normalizedPlainLedger521 true).backed
  table := (normalizedPlainLedger521 true).table
  frames := []
  tableAttached := (normalizedPlainLedger521 true).tableAttached
  released := (normalizedPlainLedger521 true).released
  visible := (normalizedPlainLedger521 true).visible

def repeatedReport521 : G08PlainReport521 :=
  {normalizedFixedPlainReport521 with localReport :=
    {normalizedFixedPlainReport521.localReport with copies := writtenCopies517 sameWrittenBinderTree521 ⟨30,31,32⟩}}

def collapsedRepeatedReport521 : G08PlainReport521 :=
  {repeatedReport521 with localReport :=
    {repeatedReport521.localReport with copies := [(101,(30,31,32))]}}

theorem same_authored_binder_normalizes_once_without_losing_its_three_original_capture_occurrences521 :
    normalize (authoredPlainTagTree517 fixtureTag517 sameWrittenBinderTree521) = .variant fixtureTag517 (.var 101) ∧
    repeatedReport521.localReport.copies = [(101,(30,31,32)),(101,(30,31,32)),(101,(30,31,32))] ∧
    checkFinitePlain521 repeatedProblem521 repeatedLedger521 repeatedReport521 [30,31,32,0] = true ∧
    checkFinitePlain521 repeatedProblem521 repeatedLedger521 collapsedRepeatedReport521 [30,31,32,0] = false := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517.Fixture
