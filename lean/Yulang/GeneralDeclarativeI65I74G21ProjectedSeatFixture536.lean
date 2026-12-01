import Yulang.GeneralDeclarativeI65I74G21ProjectedRoster536
import Yulang.GeneralDeclarativeI65I74G21TwoOriginalArguments535

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.G21OriginalKind535.RosterFixture536

open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem liftProblem)
open GeneralDeclarativeI65.I72.CandidateTape485 (visible485 rosterCell485)
open GeneralDeclarativeI65 (State Request Origin)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open ActualPair (decl firstCell secondCell twoRows)

def otherRole : Declaration := {decl with id := 93,role := 8}
def actualRival : Declaration := {decl with id := 94}

def surface : InputBundle :=
  ⟨Actual.surface.declared,Actual.surface.snapshot,⟨0,[⟨7,2,[]⟩,⟨8,2,[]⟩]⟩,
    [decl,otherRole,actualRival]⟩

def env? : Option Environment := do
  let graph ← compile Fixture.projection
  let book ← GeneralSourceMetadataBareBundle291.compile surface
  pure ⟨3,2,2,Fixture.projection,graph,book⟩

def env : Environment := env?.get (by decide +kernel)
def s : State := {ActualPair.s with current := {ActualPair.s.current with environment := env}}

def problemOf (core : State) (q : Request) : FullProblem :=
  liftProblem ⟨⟨core,⟨fun _ _ _ _ => none⟩⟩,q⟩

def p : FullProblem := problemOf s ActualPair.q
def first : ProjectionSeatWire536 := ⟨0,0,twoRows⟩
def rival : ProjectionSeatWire536 := ⟨1,2,twoRows⟩
def actual : List ProjectionSeatWire536 := [first,rival]
def observe (r : ProjectedSeat536) : Nat × Nat × Nat := (r.visibleIndex,r.rawIndex,r.declaration.id)

theorem actual_two_complete_seats_remain_0_and_2_after_a_raw_gap536 :
    visible485 p = [decl,actualRival] ∧ rosterCell485 p 0 = some (0,decl) ∧
    rosterCell485 p 1 = some (2,actualRival) ∧
    (readProjectedRoster536 p actual).map (List.map observe) = some [(0,0,91),(1,2,94)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem omitted_or_readdressed_actual_rival_does_not_leave_a_partial_success536 :
    readProjectedRoster536 p [first] = none ∧
    readProjectedRoster536 p [rival,first] = none ∧
    readProjectedRoster536 p [first,{rival with rawIndex := 1}] = none ∧
    readProjectedRoster536 p [first,{rival with visibleIndex := 0}] = none ∧
    readProjectedRoster536 p [first,rival,rival] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.RosterFixture536
