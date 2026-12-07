import Yulang.I143ConflictFibres686
import Audit.I143C686FiniteCheck

namespace Yulang.I143.C686.FibreAudit
open Common (Occurrence)
open CommonSignedChoiceSolver (Problem)
open ConflictFibres (hasWitness)
open ConflictWitness (collision)
open FiniteCheckAudit (zero one shifting)

def other : Occurrence := (15,[0])
def twoKeys : Problem 2 := ⟨shifting.clauses,[(0,zero),(1,other)]⟩

theorem two_fibres_found : hasWitness twoKeys collision [zero,one,other] = true := rfl
theorem no_cross_key_transfer : hasWitness twoKeys collision [zero,other] = false := rfl
theorem head_key_missing : hasWitness twoKeys collision [zero,one] = false := rfl

end Yulang.I143.C686.FibreAudit

#print axioms Yulang.I143.C686.ConflictFibres.fibre_mem
#print axioms Yulang.I143.C686.ConflictFibres.project
#print axioms Yulang.I143.C686.ConflictFibres.combine
#print axioms Yulang.I143.C686.ConflictFibres.exists_exact
#print axioms Yulang.I143.C686.ConflictFibres.hasWitness_exact
#print axioms Yulang.I143.C686.FibreAudit.two_fibres_found
#print axioms Yulang.I143.C686.FibreAudit.no_cross_key_transfer
#print axioms Yulang.I143.C686.FibreAudit.head_key_missing
