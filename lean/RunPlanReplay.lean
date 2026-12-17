import Yulang.ReceiverScope
import Yulang.BypassSearch

/-!
Check that changing the shared chain, the candidate slice or the printed
label invalidates the decision. The order in which an output is read back
through the graph is the opposite of that used to apply the chain.
-/
namespace Yulang.PlanReplay.Examples

private def s : Source where
  rows := [(8,[7]), (7,[5]), (5,[3]), (3,[2])]
  sources := [2]
  to := 8
  region := [8,7,5,3,2]
  eligible := none
  candidates := [(8,none,[]), (7,some (10,some [4]),[]),
    (5,none,[]), (3,some (11,none),[]), (2,none,[])]
  mask := some [4,5]
  required := true

private def a : Projected where
  cuts := [3,7]
  visits := [[7],[2],[5,3]]
  graph := [([3],.copy), ([0],.consume 11 (some [4,5])), ([2],.consume 10 (some [4]))]

private def links : PlanDecision.Links :=
  [(0,.consume 10 (some [4])), (1,.consume 11 (some [4,5]))]

example : check s (some a) = true := by decide +kernel
example : check s none = false := by decide +kernel
example : check {s with region := [8,7,5,3]} (some a) = false := by decide +kernel
example : check {s with candidates := s.candidates.drop 1} (some a) = false := by decide +kernel
example : check {s with mask := none} (some a) = false := by decide +kernel
example : check s (some {a with visits := [[7],[2],[5]]}) = false := by decide +kernel
example : check s (some {a with graph := [([0],.copy)] ++ a.graph.tail}) = false := by decide +kernel
example : PlanChain.check a.graph 2 links [1,3,2,0] = true := by decide +kernel
example : PlanChain.check a.graph 1 links [1,3,2,0] = false := by decide +kernel
example : PlanChain.check a.graph 2 links [1,2,3,0] = false := by decide +kernel
example : PlanDecision.checkGraph a.graph [1] 2 false true true 2 = false := by decide +kernel
example : PlanDecision.checkGraph a.graph [1,3] 2 false true true 2 = true := by decide +kernel
example : PlanDecision.checkGraph a.graph [1,3] 2 false true true 1 = false := by decide +kernel
example : PlanDecision.checkChain 2 links 2 false true true 2 = true := by decide +kernel

-- A protected mark can bypass a catch but cannot create a missing route.
private def result (used : List Nat) (passed : Bool) (out : Option PlanSurvival.Mark) :=
  PlanAtom.check (some [4,5]) (4,0,[-1,2]) (4,0,[0,-1,2]) [(4,0)]
    (some (.chain 2 links)) used [] [] none (some passed) out

example : result [11] false none = true := by decide +kernel
example : result [11] true (some (4,0,[-1,2])) = false := by decide +kernel
example : result [11,10] true (some (4,0,[-1,2])) = true := by decide +kernel
example : result [11,10] true (some (4,0,[2])) = false := by decide +kernel

-- An exposed removal must short-circuit before asking the consumers.
example : PlanAtom.check none (4,0,[]) (4,0,[0]) [(4,0)] (some (.graph a.graph))
    [] [] [] (some true) none none = true := by decide +kernel
example : PlanAtom.check none (4,0,[]) (4,0,[0]) [(4,0)] (some (.graph a.graph))
    [] [] [1,3] (some true) (some false) none = false := by decide +kernel
example : PlanAtom.check none (4,1,[]) (4,1,[0]) [(4,0)] (some (.graph a.graph))
    [] [] [] (some true) none none = false := by decide +kernel

-- Site 7 is live but its receiver has no direct input. Site 3
-- consumes the original 2 before it can reach 7.
open ConsumerPlans (Context Probe Attempt)

private def context : Context where
  data := ⟨[2,10,11], [(6,[10])], [(3,11),(7,6)],
    [(11,[11],[11],false),(6,[6,10],[10],false)],
    [(3,11),(7,6)], [(3,11),(7,10)], s.rows, [(3,[3,2]),(7,[7,5,3])],
    [(2,[3])], [(3,[7])], [3,7], [3,7], [(11,[2]),(10,[])]⟩
  masks := [(3,none),(7,some [4])]
  contracts := [(2,some [4,5])]
  handled := []

private def probe : Probe := ⟨s.to, s.region, s.candidates, s.mask, some a⟩
private def run : Attempt := ⟨2,[3,7],[3,7],some probe⟩

example : ConsumerPlans.check context [run, ⟨11,[],[],none⟩] = true := by decide +kernel
example : ConsumerPlans.check context [{run with probe := none}] = false := by decide +kernel
example : ConsumerPlans.check context [{run with reached := [3]}] = false := by decide +kernel
example : ConsumerPlans.check context [{run with src := 11}] = false := by decide +kernel
example : ConsumerPlans.check {context with masks := [(3,none),(7,none)]} [run] = false :=
  by decide +kernel
example : ConsumerPlans.check {context with contracts := []} [run] = false := by decide +kernel
example : ConsumerPlans.check {context with handled := [(5,[(4,1)])]} [run] = false :=
  by decide +kernel
example : ConsumerPlans.check
    {context with data.inputs := [(11,[2]), (10,[2])]} [run] = false := by decide +kernel
example : ConsumerPlans.check
    {context with data.inputs := [(11,[2])]} [run] = false := by decide +kernel
example : ConsumerPlans.check
    {context with data.forwarded := [(6,[10,9])]} [run] = false := by decide +kernel
example : ConsumerPlans.check
    {context with data.next := []} [run] = false := by decide +kernel
example : ConsumerPlans.check
    {context with data.consumers := [(3,11)]} [run] = false := by decide +kernel

-- From the same slot 11 we can initially call 11 or later receive 13.
-- Omitting an interior choice or collapsing its permission loses an arm.
private def fork : ConsumerExpansion.Edit :=
  ⟨14, [15,16,17], none, [6], none,
    [([14],some (11,none)), ([14],some (12,none)), ([14],some (13,none))]⟩

private def expansion (targets : List Nat) (e : Option ConsumerExpansion.Edit) :=
  ConsumerExpansion.check [(7,[11,12]), (11,[13])] [11,12,13]
    [(7,[7,12,11,13],targets)] [(⟨8,7,none,[6]⟩,e)]

example : expansion [11,12,13] (some fork) = true := by decide +kernel
example : expansion [12,13] (some fork) = false := by decide +kernel
example : expansion [11,12,13] none = false := by decide +kernel
example : expansion [11,12,13] (some {fork with branches :=
    ([14],some (11,some [])) :: fork.branches.tail}) = false := by decide +kernel
example : expansion [11,12,13] (some {fork with moved := []}) = false := by decide +kernel
example : ConsumerExpansion.check [(7,[11,12])] [] [(7,[7,11,12],[11,12])]
    [(⟨8,7,none,[6]⟩,none)] = true := by decide +kernel

private def ports : List BoundaryShape.Port :=
  [(some (1,2,0),none,[],[],[]), (some (2,2,11),none,[],[],[]), (none,none,[],[],[])]

example : BoundaryShape.checkSlots ports [0] [0,3,4,5] [11] = true := by decide +kernel
example : BoundaryShape.checkSlots ports [0] [0,3,4,5] [0,11] = false := by decide +kernel
example : BoundaryShape.checkSlots ports [0] [0,3,4,5] [] = false := by decide +kernel
example : ReceiverScope.check [(6,[10]),(10,[9])] [10] context [run] = true := by decide +kernel
example : ReceiverScope.check [(6,[10]),(10,[9])] [11] context [run] = false := by decide +kernel
example : ReceiverScope.check [(6,[10]),(10,[9])] [6,10] context [run] = true := by decide +kernel

private def defaults := ReceiverScope.defaults [(1,2,3,4),(3,5,6,7)] [1,2] 9
example : defaults 10 [(7,[9])] [(7,[8,9])] = true := by decide +kernel
example : defaults 9 [(7,[9])] [(7,[8,9])] = false := by decide +kernel
example : defaults 10 [(7,[9])] [(7,[8])] = false := by decide +kernel
example : defaults 10 [(7,[9])] [(7,[8,9]),(9,[8])] = false := by decide +kernel

private def bypass := BypassSearch.check [(1,[2,3])] [] [] [] (7,0) [1] 2
example : bypass [3] [1,3,2] true = true := by decide +kernel
example : bypass [2] [1,3,2] true = false := by decide +kernel
example : bypass [2] [1,3,2] false = true := by decide +kernel
example : bypass [3] [1,3] false = false := by decide +kernel

private def direct : PlanDecision.Graph := [([3,0],.copy)] ++ a.graph.tail
example : PlanBypass.check true a.graph direct = true := by decide +kernel
example : PlanBypass.check true a.graph a.graph = false := by decide +kernel
example : PlanBypass.check true a.graph [([0],.copy)] = false := by decide +kernel
example : PlanBypass.check false a.graph direct = false := by decide +kernel

end Yulang.PlanReplay.Examples
