import Yulang.GeneralDeclarativeI65I74G07C415DiscoveredReport511

set_option maxHeartbeats 20000000

/-! Reuse the actual closed X4 source data from the C415 audit, so the
regression compares both readers on one state, without importing an Audit. -/

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
open ClosedResidual415
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarations (Declaration)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)
open GeneralDeclarativeHead320 (Equation)
open Checker408 (Problem Result)
open CommonNominalFullCarrier (Ty record subtype_refl)

def bodies : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def parent : Declaration := ⟨57,7,[OpenTail414.openHead 20 9 8],
  [OpenTail414.tailRequirement 8 8 66],[],[]⟩
def child : Declaration := ⟨58,8,[childHead415 21 10 13],[],[],[]⟩

def surface (ds : List Declaration) (declared : Bool) : InputBundle :=
  let tags : List Row := [⟨9,some ⟨[],9⟩,.primitive (.scalar .int)⟩,
                         ⟨10,some ⟨[],10⟩,.primitive .emptyRecord⟩]
  ⟨⟨.absent,tags⟩,⟨.absent,tags⟩,⟨1,if declared then [⟨7,1,[]⟩,⟨8,1,[]⟩] else []⟩,ds⟩

def rootRow : Equation := ⟨0,wholeExpr 20 1 21 2⟩
def xRow : Equation := OpenTail414.intRow 1
def yRow : Equation := strRow 2
def tailRow : Equation := ⟨3,residualExpr 21 2⟩
def splitRow : Equation := OpenTail414.openRow 0 20 1 3
def ordinary : GeneralDeclarativeHead320.State := ⟨⟨[],[]⟩,[rootRow,xRow,yRow,tailRow,splitRow]⟩

def build (ds : List Declaration := [parent,child])
    (raw : GeneralDeclarativeHead320.State := ordinary) (declared : Bool := true) : Option Problem := do
  let program ← compile bodies
  let src ← GeneralSourceMetadataBareBundle291.compile (surface ds declared)
  let e : Environment := ⟨0,0,0,bodies,program,src⟩
  let s : GeneralDeclarativeI65.State :=
    ⟨⟨e,raw,[]⟩,[],[⟨0,[44],wholeOriginal 20 1 21 2⟩],[]⟩
  let atlas : B6OccurrenceAtlas401 s := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨s,atlas⟩,⟨[61],⟨7,[⟨0,0,0⟩],[]⟩⟩⟩

def wire : ClosedWire := ⟨⟨0,0,1,2,3,4⟩,0,1,
  ⟨[0,1,2,3],[0,1,1,2]⟩,⟨[0,1,2,3],[2,0,2,2]⟩,
  ⟨[0,1,2,3],[2,2,1,0]⟩,⟨[0,1,2,3],[2,2,0,2]⟩⟩
def report : Result := exactReport parent child
def checkOpt (p : Option Problem := build) (r : Result := report) (w : Witness := .closedRows wire) :
    Bool := (p.map fun data => check data r w).getD false


def originalProblem511 : Problem := build.get (by decide +kernel)

theorem legacy_discovery_needs_no_old_row_indices_or_escape_colours511 :
    deriveClosedSourceReport511 originalProblem511 = some report :=
  every_previously_accepted_C415_packet_has_the_same_source_derived_report511 originalProblem511 report wire (by decide +kernel)

def concreteTailAndOriginalWhere511 (p : Problem) : Option (Nat × List (List Nat) × Nat × Nat) :=
  (discoverOldClosedSelection511 p).map fun v =>
    (v.rows.residual,v.parent.event.kids.map GeneralDeclarativeI65.Request.occurrence,
      v.parent.candidate.ordinal,v.child.candidate.ordinal)

theorem discovery_keeps_actual_remainder_location_and_where_ordinal511 :
    concreteTailAndOriginalWhere511 originalProblem511 = some (3,[[61,0]],0,1) := by decide +kernel

def hasClosed511 (raw : GeneralDeclarativeHead320.State) : Bool :=
  ((build [parent,child] raw).bind deriveClosedSourceReport511).isSome

theorem legacy_source_discovery_cannot_recover_forged_missing_or_ambiguous_split511 :
    hasClosed511 {ordinary with equations := [rootRow,xRow,yRow,⟨3,residualExpr 20 2⟩,splitRow]} = false ∧
    hasClosed511 {ordinary with equations := [rootRow,xRow,yRow,tailRow]} = false ∧
    hasClosed511 {ordinary with equations := [rootRow,xRow,yRow,tailRow,splitRow,splitRow]} = false := by
  decide +kernel

theorem actual_raw_cycle_is_not_masked_by_concrete_closed_source_rows511 :
    hasClosed511 {ordinary with equations := ordinary.equations ++ [⟨0,.variant 33 (.variable 0)⟩]} =
      false := by decide +kernel

theorem source_discovery_is_not_tied_to_a_permutation_of_real_equation_positions511 :
    ((build [parent,child] {ordinary with equations := ordinary.equations.reverse}).bind
      (fun p => concreteTailAndOriginalWhere511 p)) = some (3,[[61,0]],0,1) := by decide +kernel

theorem no_alternative_role_or_changed_report_is_manufactured511 :
    ((build [parent]).bind deriveClosedSourceReport511).isSome = false ∧
    ((build [parent,{parent with id := 59},child]).bind deriveClosedSourceReport511).isSome = false ∧
    checkDiscoveredClosedReport511 originalProblem511 (Check408.nullaryReport parent) = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.LegacyFixture511
