import Yulang.GeneralDeclarativeI65I74G21OrderedGroundTable537
import Yulang.GeneralDeclarativeI65I74G21SameNumberFixture537

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000
namespace Yulang.G21OriginalKind535.Actual

open GeneralDeclarativeI65 (State Model Fits)
open CommonNominalFullCarrier (Ty nominal subtype_refl)
open PresenceNormalForm (Atom)

def originalGroundRows537 : List (Atom Nat) :=
  [.rowLe (.var 5) .empty,.tyLe (.var 5) (.base .bool),
    .tyLe (.base .bool) (.var 5),.rowLe (.var 12) .empty]

def groundedState537 : State := replaceOrdinary536 sameNumberState537
  {sameNumberState537.current.ordinary with normal := ⟨originalGroundRows537,[]⟩}

def fullGrounded537 := readFullNativeObservation537 groundedState537 q ok Fixture.complete inlinePositions536 0

def originalGroundWires537 : List GroundLeafWire537 :=
  [.rowUpperEmpty 5 0,.valueRows 5 .bool 1 2,.rowUpperEmpty 12 3,.inline .int]

def groundLabels537 : List GroundColor537 :=
  [.emptyEffect,.valueBase .bool,.emptyEffect,.valueBase .int]

def collectGround537 (ws : List GroundLeafWire537) : Option (List GroundColor537) :=
  fullGrounded537.bind fun source => readGroundRows537 groundedState537 source.args ws

theorem genuine_ground_table_keeps_the_unused_value_and_effect_colors537 :
    collectGround537 originalGroundWires537 = some groundLabels537 ∧
    fullGrounded537.map properTypedOperands537 = some [(3,.int)] := by
  exact ⟨by decide +kernel,rfl⟩

theorem ground_table_rejects_cross_channel_wrong_source_or_dropped_unvisited_rows537 :
    collectGround537 [.rowUpperEmpty 5 1,.valueRows 5 .bool 1 2,.rowUpperEmpty 12 3,.inline .int] = none ∧
    collectGround537 [.rowUpperEmpty 5 0,.valueRows 5 .bool 0 2,.rowUpperEmpty 12 3,.inline .int] = none ∧
    collectGround537 [.rowUpperEmpty 5 0,.valueRows 5 .int 1 2,.rowUpperEmpty 12 3,.inline .int] = none ∧
    collectGround537 [.rowUpperEmpty 5 0,.rowUpperEmpty 12 3,.inline .int] = none ∧
    collectGround537 [.rowUpperEmpty 5 0,.valueRows 5 .bool 1 2,.rowUpperEmpty 12 3,.inline .bool] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def fittedValue537 (n : Nat) : Ty :=
  if n = 1 then nominal 9 [.inl (.base .bool),.inl (.base .bool),.inl (.base .unit),.inl (.base .int)]
  else if n = 5 then .base .bool else if n = 15 then .base .int else .base .unit

def groundedModel537 : Model :=
  ⟨fun n => (fittedValue537 n,Common.rowEmpty),fun _ => none,
    fun n => if n = 1 then some sameNumberLeft537 else if n = 2 then some right else none⟩

theorem original_mixed_lower_ground_table_has_a_nonvacuous_fitted_model537 :
    Fits groundedState537 groundedModel537 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro atom h
    change atom ∈ originalGroundRows537 at h
    simp only [originalGroundRows537,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · intro key present
      exact present
    · exact subtype_refl _
    · exact subtype_refl _
    · intro key present
      exact present
  · intro pair h
    cases h
  · intro eq h
    change eq ∈ [sameNumberRaw537,rawLeaf] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨subtype_refl _,subtype_refl _⟩
    · exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ h
    cases h
  · intro orig h
    change orig ∈ [{lo with endpoint := sameNumberLeft537},hi] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

end Yulang.G21OriginalKind535.Actual
