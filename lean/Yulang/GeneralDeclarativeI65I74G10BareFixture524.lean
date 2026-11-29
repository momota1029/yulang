import Yulang.GeneralDeclarativeI65I74G10ActualBareReader524
import Yulang.GeneralDeclarativeI65I74G10BareElection524
import Yulang.GeneralDeclarativeI65I74OpaqueVisibility448
import Yulang.GeneralDeclarativeI65I74OpaqueWholeEntry448
import Yulang.GeneralDeclarativeI65I74G10SignedElection524

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open GeneralDeclarativeI65
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach support visible_iff)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open Opaque448 (NamedWire)
open Opaque448.VisibleInput
open CandidateTape485
open MergedAmbiguity522 (G09OriginalReader522)

def bodySource524 : Source 4 0 0 :=
  ⟨[⟨90,[]⟩,⟨91,[]⟩,⟨92,[]⟩],
    fun i => if i.val = 0 then .union (.variant 3 (.inl 2)) (.variant 4 (.inl 3))
      else if i.val = 1 then .base .bool else if i.val = 2 then .nominal 90 [] else .base .unit,
    fun i => i.elim0⟩

def firstRival524 : Declaration := ⟨100,7,[.app 91 []],[],[],[]⟩
def winner524 : Declaration := ⟨101,7,[.app 90 []],[],[],[]⟩
def secondRival524 : Declaration := ⟨102,7,[.app 92 []],[],[],[]⟩
def differentRole524 : Declaration := ⟨111,8,[],[],[],[]⟩
def hiddenMatch524 : Declaration := ⟨112,7,[.app 90 []],[],[],[]⟩

def bareBase524 : InputBundle :=
  let rows : List Row := [⟨90,some ⟨[],90⟩,.unclassified⟩,⟨91,some ⟨[],91⟩,.unclassified⟩,
    ⟨92,some ⟨[],92⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[⟨7,1,[]⟩,⟨8,0,[]⟩]⟩,[]⟩

def bareScope524 : CallerScope := ⟨[27],1,[2,3],[100,101,102,111,112]⟩

def bareCatalogue524 : List LocatedDeclaration :=
  [⟨2,firstRival524⟩,⟨1,differentRole524⟩,⟨4,hiddenMatch524⟩,⟨1,winner524⟩,⟨3,secondRival524⟩]

def bareTracked524 : Origin := ⟨9,[42],.nominal 90 []⟩
def bareArgument524 : Capture := ⟨9,9,9⟩

def bareEnvironment524 : Option Environment := do
  let variance ← compile bodySource524
  let book ← GeneralSourceMetadataBareBundle291.compile (projectInput bareBase524 bareScope524 bareCatalogue524)
  pure ⟨4,0,0,bodySource524,variance,book⟩

def bareCore524 : GeneralDeclarativeI65.State :=
  ⟨⟨bareEnvironment524.get (by decide +kernel),⟨⟨[],[]⟩,[⟨9,.nominal 90 []⟩]⟩,[]⟩,
    List.replicate 93 [],[bareTracked524],[]⟩
def bareProblem524 : FullProblem :=
  liftProblem ⟨⟨bareCore524,⟨fun _ _ _ _ => none⟩⟩,⟨bareScope524.occurrence,⟨7,[bareArgument524],[]⟩⟩⟩
def bareTable524 : Table := ⟨bareCore524.current.ordinary.equations,[],[]⟩
def bareAttached524 : Attached bareCore524.current.ordinary bareTable524 :=
  (attach _ _).get (by decide +kernel)
def bareLedger524 : SourceLedger502 bareProblem524 where
  done := (· ∈ bareTable524.released)
  backed := support bareAttached524
  table := bareTable524
  frames := []
  tableAttached := ⟨bareAttached524⟩
  released := by intro _ _; rfl
  visible := fun e => (visible_iff bareAttached524 e).symm
def bareWire524 : NamedWire := ⟨0,⟨[],[0]⟩⟩
def bareReader524 : G09OriginalReader522 bareLedger524 := readG10Bare524 bareWire524
def bareExpectedMarks524 : List MarkedSeat524 :=
  [⟨⟨0,0,100⟩,.incompatible⟩,⟨⟨1,2,101⟩,.matched⟩,⟨⟨2,3,102⟩,.incompatible⟩]

theorem actual_bare_original_source_marks_include_two_real_incompatible_names524 :
    (declared485 bareProblem524).map Declaration.id = [100,111,101,102] ∧
    (visible485 bareProblem524).map Declaration.id = [100,101,102] ∧
    readOriginalMarks524 bareReader524 0 (visible485 bareProblem524) = some bareExpectedMarks524 := by
  decide +kernel

theorem original_bare_source_checks_each_physical_seat_before_selecting524 :
    checkOriginalMarks524 bareReader524 bareExpectedMarks524 = true ∧
    electOriginalSeat524 bareReader524 (some (.allSafe [0,2,3])) = some ⟨1,2,101⟩ := by
  decide +kernel

def bareMissingMiddle524 : G09OriginalReader522 bareLedger524 :=
  fun i raw d seat => if i = 1 then none else bareReader524 i raw d seat

def bareCompressedMarks524 : List MarkedSeat524 :=
  [⟨⟨0,0,100⟩,.incompatible⟩,⟨⟨1,1,101⟩,.matched⟩,⟨⟨2,2,102⟩,.incompatible⟩]

theorem a_real_bare_choice_cannot_skip_a_slot_relabel_a_miss_or_compress_raw_ordinals524 :
    checkOriginalMarks524 bareMissingMiddle524 bareExpectedMarks524 = false ∧
    electOriginalSeat524 bareMissingMiddle524 (some (.allSafe [0,2,3])) = none ∧
    checkOriginalMarks524 bareReader524 bareCompressedMarks524 = false ∧
    electOriginalSeat524 bareReader524 (some (.allSafe [0,1,2])) = none ∧
    checkOriginalMarks524 bareReader524
      [⟨⟨0,0,100⟩,.incompatible⟩,⟨⟨1,2,101⟩,.matched⟩,⟨⟨2,3,102⟩,.deferred⟩] = false := by
  decide +kernel

def actualBareReport524 : Checker408.Result := Check408.nullaryReport winner524

theorem opaque_root_and_two_real_rivals_yield_the_same_old_selected_report524 :
    electBareSource524 (s := bareLedger524) bareWire524 = some ⟨1,2,101⟩ ∧
    Opaque448.Whole.check_full448 bareProblem524 actualBareReport524 (.wholeBare bareWire524) = true ∧
    Opaque448.Whole.check_full448 bareProblem524 (Check408.nullaryReport secondRival524)
      (.wholeBare bareWire524) = false := by
  decide +kernel

def bareModel524 : I72.Model :=
  ⟨fun _ => (CommonNominalFullCarrier.nominal 90 [],Common.rowEmpty),
    fun _ => none,fun n => if n = 9 then some (.nominal 90 []) else none⟩

theorem the_actual_two_rival_fixture_has_a_real_full_fitting_model524 :
    FitsFull bareProblem524.state bareModel524 := by
  refine ⟨⟨⟨⟨⟨PresenceNormalForm.all_nil _ _,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ absent; cases absent
  · intro item atRow
    have eq : item = (⟨9,.nominal 90 []⟩ : GeneralDeclarativeHead320.Equation) := List.mem_singleton.mp atRow
    cases eq
    exact ⟨CommonNominalFullCarrier.subtype_refl _,CommonNominalFullCarrier.subtype_refl _⟩
  · intro _ absent; cases absent
  · intro item atOrigin
    have eq : item = bareTracked524 := List.mem_singleton.mp atOrigin
    cases eq
    rfl
  · intro _ absent; cases absent

theorem the_old_no_write_report_remains_sound_in_the_actual_same_fixture_model524 :
    Opaque448.Whole.ReportEvidence448 bareProblem524 bareModel524 actualBareReport524 :=
  (Opaque448.Whole.check_full_sound448 _ _ _
    opaque_root_and_two_real_rivals_yield_the_same_old_selected_report524.2.1).2 _
    the_actual_two_rival_fixture_has_a_real_full_fitting_model524

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
