import Yulang.GeneralDeclarativeI65I74G21AutomaticRoster536
import Yulang.GeneralDeclarativeI65I74G21ProjectedSeatFixture536

set_option maxRecDepth 23000
set_option maxHeartbeats 16000000
namespace Yulang.G21OriginalKind535.RosterFixture536

open GeneralDeclarations (Declaration)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralDeclarativeI65 (State)

def discoverAndReplay536 :=
  (discoverRoster536 p).bind (readProjectedRoster536 p)

theorem automatic_original_roster_replays_every_physical_candidate536 :
    (discoverRoster536 p).map (List.map fun w => (w.visibleIndex,w.rawIndex)) = some [(0,0),(1,2)] ∧
    discoverAndReplay536.map (List.map observe) = some [(0,0,91),(1,2,94)] := by
  exact ⟨rfl,rfl⟩

def unsupportedRival536 : Declaration :=
  { actualRival with head :=
    [.app 9 [.var 6,.var 10,.var 11,.app 21 []],.app 9 [.var 16,.var 17,.var 18,.app 21 []]] }

def otherSurface536 : InputBundle :=
  ⟨Actual.surface.declared,Actual.surface.snapshot,⟨0,[⟨7,2,[]⟩,⟨8,2,[]⟩]⟩,
    [ActualPair.decl,otherRole,unsupportedRival536]⟩

def otherEnv?536 : Option Environment := do
  let graph ← compile Fixture.projection
  let book ← GeneralSourceMetadataBareBundle291.compile otherSurface536
  pure ⟨3,2,2,Fixture.projection,graph,book⟩

def otherEnv536 : Environment := otherEnv?536.get (by decide +kernel)
def otherS536 : State := {s with current := {s.current with environment := otherEnv536}}
def otherProblem536 := problemOf otherS536 ActualPair.q

theorem one_unread_rival_blocks_complete_discovery_but_does_not_erase_the_first_reader536 :
    (discoverSeat536 otherProblem536 0).isSome = true ∧
    discoverSeat536 otherProblem536 1 = none ∧
    discoverRoster536 otherProblem536 = none := by
  exact ⟨rfl,rfl,rfl⟩

end Yulang.G21OriginalKind535.RosterFixture536
