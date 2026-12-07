import Yulang.I143FiniteConflictSolve686

namespace Yulang.I143.C686.FiniteCheckAudit
open Common (Occurrence)
open CommonSignedChoiceSolver (Problem)
open ConflictWitness (collision)
open FiniteConflictSolve (solve)

def zero : Occurrence := (11,[0])
def one : Occurrence := (11,[1])

def shifting : Problem 2 := ⟨[⟨0,.shift 0 (.only []) 1,[1]⟩],[(0,zero)]⟩
def identity : Problem 2 := ⟨[⟨0,.identity,[1]⟩],[(0,zero)]⟩

theorem outside_not_dropped : solve [zero] shifting collision = [] := rfl
theorem in_scope_unique : solve [zero,one] shifting collision = [[(0,zero),(1,one)]] := rfl
theorem incompatible_with_identity : solve [zero,one] identity collision = [] := rfl

end Yulang.I143.C686.FiniteCheckAudit

#print axioms Yulang.I143.C686.FiniteConflictCheck.in_universe
#print axioms Yulang.I143.C686.FiniteConflictCheck.flow_exact
#print axioms Yulang.I143.C686.FiniteConflictCheck.conflict_exact
#print axioms Yulang.I143.C686.FiniteConflictCheck.check_exact
#print axioms Yulang.I143.C686.FiniteConflictSolve.chosen_subset
#print axioms Yulang.I143.C686.FiniteConflictSolve.filter_chosen
#print axioms Yulang.I143.C686.FiniteConflictSolve.sound
#print axioms Yulang.I143.C686.FiniteConflictSolve.complete
#print axioms Yulang.I143.C686.FiniteConflictSolve.extract_exact
#print axioms Yulang.I143.C686.FiniteCheckAudit.outside_not_dropped
#print axioms Yulang.I143.C686.FiniteCheckAudit.in_scope_unique
#print axioms Yulang.I143.C686.FiniteCheckAudit.incompatible_with_identity
