import Yulang.GeneralDeclarativeI65I74G20ProofTreeSound550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals
open Yulang.G21OriginalKind535 (Site declaredAt)

mutual
def inspectG20Tree (s : State) (U : G20OrdinarySupply) : Nat → Bool → Obligation Nat → G20Tree → Bool
  | 0,_,_,_ => false
  | _+1,_,.value (.ordinary a) (.ordinary b),.valueLeaf w => U.test s (.value (.ordinary a) (.ordinary b)) w
  | _+1,_,.row a b,.rowLeaf w => U.test s (.row a b) w
  | n+1,c,.value (.nominal l xs) (.nominal r ys),.nominal key tape =>
    if l = key ∧ r = key then
      match s.modes[key]? with
      | some ps => inspectG20Slots s U n c key ps.length 0 ps xs ys tape
      | none => false
    else false
  | _+1,_,_,_ => false

def inspectG20Slots (s : State) (U : G20OrdinarySupply) : Nat → Bool → Nat → Nat → Nat →
    List Parameter → List (Argument Nat) → List (Argument Nat) → List (Site × List G20Tree) → Bool
  | 0,_,_,_,_,_,_,_,_ => false
  | _+1,_,_,_,_,[],[],[],[] => true
  | n+1,c,key,arity,i,p::ps,a::xs,b::ys,(st,proofs)::tail =>
    decide (st = ⟨i,p⟩) && decide (declaredAt s.current.environment s.modes key arity i = some p) &&
    (match decomposeArgument (effectiveParameter c p) a b with
    | some obs => inspectG20Children s U n (childContext c p) obs proofs
    | none => false) &&
    inspectG20Slots s U n c key arity (i+1) ps xs ys tail
  | _+1,_,_,_,_,_,_,_,_ => false

def inspectG20Children (s : State) (U : G20OrdinarySupply) :
    Nat → Bool → List (Obligation Nat) → List G20Tree → Bool
  | 0,_,_,_ => false
  | _+1,_,[],[] => true
  | n+1,c,x::xs,t::ts => inspectG20Tree s U n c x t && inspectG20Children s U n c xs ts
  | _+1,_,_,_ => false
end

end Yulang.I107FixedGoals550
