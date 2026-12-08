import Yulang.I144PrunedReplayC692

/-! Exact static branch accounting before allocating clause products.
No threshold changes the source fragment or rejects a source. -/
namespace Yulang.I144.C692.ClauseCount
open CommonEffectFormula (Formula)
open CommonEffectClauseNormalisation (normalise normaliseCore product ordinaryUpper)
open CommonEffectClauses (Clause)

def core : Core.PresenceGeneration.Formula α → Nat
  | .top => 1
  | .bot => 0
  | .tyLe .. | .rowLe .. => 1
  | .and a b => core a * core b
  | .or a b => core a + core b
  | .existsSlot a => core a

theorem product_count (a b : List (Clause s α)) : (product a b).length = a.length * b.length := by
  induction a with
  | nil => exact (Nat.zero_mul b.length).symm
  | cons x xs ih =>
    change ((b.map x.combine) ++ product xs b).length = (xs.length+1) * b.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

theorem core_exact (f : Core.PresenceGeneration.Formula α) :
    (normaliseCore (scopes := s) f).length = core f := by
  induction f with
  | top | bot | tyLe | rowLe => rfl
  | and a b l r => simp only [normaliseCore,core,product_count,l,r]
  | or a b l r => simp only [normaliseCore,core,List.length_append,l,r]
  | existsSlot a h => simp only [normaliseCore,core,List.length_map,h]

def branches : Formula s α → Option Nat
  | .core c => some (core c)
  | .rowLe _ r => (ordinaryUpper r).map fun _ => 1
  | .and a b => do return (← branches a) * (← branches b)
  | .or a b => do return (← branches a) + (← branches b)
  | .existsSlot b => branches b
  | .existsTypes _ b => branches b
  | .forallTypes _ _ => none

theorem branches_exact (f : Formula s α) : (normalise f).map List.length = branches f := by
  induction f with
  | core c => exact congrArg some (core_exact c)
  | rowLe a b => cases h : ordinaryUpper b <;> simp [normalise,branches,h]
  | and a b la lb => cases ha : normalise a <;> cases hb : normalise b <;>
      simp [normalise,branches,ha,hb,← la,← lb,product_count]
  | or a b la lb => cases ha : normalise a <;> cases hb : normalise b <;>
      simp [normalise,branches,ha,hb,← la,← lb,List.length_append]
  | existsSlot a h => cases ha : normalise a <;> simp [normalise,branches,ha,← h]
  | existsTypes n a h => cases ha : normalise a <;> simp [normalise,branches,ha,← h]
  | forallTypes => rfl

open Yulang.I141.C675 (eraseZeroUniversals)
open FamilyModelControls (nestedPlan boolVal)

theorem nested_original_count :
    branches (eraseZeroUniversals (FamilyResidual.specialize nestedPlan boolVal)) = some 4 := rfl

theorem nested_pruned_count :
    branches (eraseZeroUniversals (FamilyResidual.specialize (Prune.packet EscapeControls.twoLetsInput) boolVal)) = some 1 := rfl

end Yulang.I144.C692.ClauseCount
