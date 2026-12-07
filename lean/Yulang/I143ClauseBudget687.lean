import Yulang.I143CapturedLocalElimination687

/-! Measure exact DNF size before any solver exploration. These checks
do not choose a resource cutoff and do not rewrite inference. -/
namespace Yulang.I143.C687.ClauseBudget
open CommonEffectClauseNormalisation (normalise normaliseCore product ordinaryUpper)
open CommonEffectClauses (Clause)
open CommonEffectFormula (Formula)

theorem product_length (a b : List (Clause s α)) :
    (product a b).length = a.length * b.length := by
  induction a with
  | nil => simp [product]
  | cons a rest ih =>
    simp only [product,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

def countCore : Core.PresenceGeneration.Formula α → Nat
  | .top | .tyLe .. | .rowLe .. => 1
  | .bot => 0
  | .and a b => countCore a * countCore b
  | .or a b => countCore a + countCore b
  | .existsSlot f => countCore f

theorem core_exact (f : Core.PresenceGeneration.Formula α) :
    (normaliseCore (scopes := s) f).length = countCore f := by
  induction f <;> simp_all [countCore,normaliseCore,product_length]

def count : Formula s α → Option Nat
  | .core f => some (countCore f)
  | .rowLe _ up => (ordinaryUpper up).map (fun _ => 1)
  | .and a b => do return (← count a) * (← count b)
  | .or a b => do return (← count a) + (← count b)
  | .existsSlot f => count f
  | .existsTypes _ f => count f
  | .forallTypes _ _ => none

theorem exact (f : Formula s α) : (normalise f).map List.length = count f := by
  induction f with
  | core t => simp [normalise,count,core_exact]
  | rowLe l u => cases h : ordinaryUpper u <;> simp [normalise,count,h]
  | and a b ihA ihB =>
    simp only [normalise,count]
    rw [← ihA,← ihB]
    cases ha : normalise a <;> cases hb : normalise b <;> simp [product_length]
  | or a b ihA ihB =>
    simp only [normalise,count]
    rw [← ihA,← ihB]
    cases ha : normalise a <;> cases hb : normalise b <;> simp
  | existsSlot g ih =>
    cases h : normalise g <;> simp_all [normalise,count]
  | existsTypes n g ih =>
    cases h : normalise g <;> simp_all [normalise,count]
  | forallTypes _ _ => rfl

end Yulang.I143.C687.ClauseBudget
