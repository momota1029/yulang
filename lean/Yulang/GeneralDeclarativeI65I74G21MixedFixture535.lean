import Yulang.GeneralDeclarativeI65I74G21OrderedKindTape535

set_option maxHeartbeats 2000000
namespace Yulang.G21OriginalKind535.Fixture
open CommonDeclaredNominalInspection (Parameter Registry)
open CommonRecursiveNominalIntervals (Endpoint Argument)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile lookup)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralSourceMetadataRows291 (Row)

def rowCov : Parameter := ⟨.row,.covariant⟩
def valueUnused : Parameter := ⟨.value,.unused⟩
def rowUnused : Parameter := ⟨.row,.unused⟩
def valueInv : Parameter := ⟨.value,.invariant⟩
def layout := [rowCov,valueUnused,rowUnused,valueInv]

def projection : Source 3 2 2 :=
  ⟨[⟨9,[(.row,2),(.value,1),(.row,3),(.value,0)]⟩],
    fun i => match i.val with
    | 0 => .arrow (.inl 1) .empty (.inl 2) (.var 0)
    | 1 => .arrow (.inr 0) .empty (.inr 0) .empty
    | _ => .base .unit,
    fun p => if p.val = 1 || p.val = 3 then 2 else 0⟩

def surface : InputBundle :=
  let rows : List Row := [⟨9,some ⟨[.row,.type,.row,.type],9⟩,.unclassified⟩]
  ⟨⟨.absent,rows⟩,⟨.absent,rows⟩,⟨0,[]⟩,[]⟩

def env? : Option Environment := do
  let graph ← compile projection
  let book ← GeneralSourceMetadataBareBundle291.compile surface
  pure ⟨3,2,2,projection,graph,book⟩

def env : Environment := env?.get (by decide +kernel)
def table : Registry := List.replicate 9 [] ++ [layout]
def row (r : Nat) : Argument Nat := .inr (.point (.var r))
def val (r : Nat) : Argument Nat := .inl (.point (.ordinary (.var r)))
def left : Endpoint Nat := .nominal 9 [row 5,val 11,row 12,val 5]
def right : Endpoint Nat := .nominal 9 [row 7,val 14,row 15,val 7]
def complete : List Site := [⟨0,rowCov⟩,⟨1,valueUnused⟩,⟨2,rowUnused⟩,⟨3,valueInv⟩]

theorem authentic_body_derives_nonadjacent_used_positions_and_unused_slots535 :
    ((compile projection).bind fun g => lookup g 9) = some layout := by decide +kernel

theorem original_four_position_tape_with_same_number_different_kinds535 :
    checkTape env table 9 4 left right complete = true ∧
      atPosition 9 0 left = some (row 5) ∧ atPosition 9 3 left = some (val 5) ∧
      row 5 ≠ val 5 := ⟨by decide +kernel,rfl,rfl,by intro h; cases h⟩

theorem tape_rejects_move_duplication_truncation_and_forged_variance535 :
    checkTape env table 9 4 left right (complete.reverse) = false ∧
    checkTape env table 9 4 left right (⟨0,rowCov⟩ :: complete) = false ∧
    checkTape env table 9 4 left right (complete.take 3) = false ∧
    checkSite env table 9 4 left right ⟨0,⟨.row,.invariant⟩⟩ = false := by decide +kernel

theorem unused_still_requires_correct_physical_kind_at_original_ordinal535 :
    checkTape env table 9 4 (.nominal 9 [row 5,row 11,row 12,val 5]) right complete = false ∧
    checkTape env table 9 4 left (.nominal 9 [row 7,val 14,val 15,val 7]) complete = false ∧
    checkTape env table 9 4 (.nominal 90 [row 5,val 11,row 12,val 5]) right complete = false := by decide +kernel

theorem empty_tape_is_not_a_fallback_for_an_unknown_constructor535 :
    checkTape env table 90 0 (.nominal 90 []) (.nominal 90 []) [] = false := by
  decide +kernel

end Yulang.G21OriginalKind535.Fixture
