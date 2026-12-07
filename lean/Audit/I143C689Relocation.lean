import Yulang.I143DeclarationRelocation689
import Audit.I143C689Frame

namespace Yulang.I143.C689.RelocationAudit
open Yulang.I143.C689.SymbolicAudit (positive expected observed_return A B C sites)
open DeclarationRelocation

def shift : Nat → Nat
  | 0 => 4
  | 2 => 1
  | v => v

def table := [C,A,B,C,A]
def moved := placed shift table sites
theorem numeric_sites_change :
    (move shift sites).request = 1 ∧ (move shift sites).handler = 4 := ⟨rfl,rfl⟩

theorem moved_still_returns :
    SymbolicEntry.infer moved = .symbolic (moveReturn shift expected) := by
  have r := returns_unchanged_reference shift table positive sites rfl ⟨rfl,rfl⟩
  exact r.trans (congrArg (carry shift moved) observed_return)

end Yulang.I143.C689.RelocationAudit
#print axioms Yulang.I143.C689.DeclarationRelocation.returns_unchanged_reference
#print axioms Yulang.I143.C689.DeclarationRelocation.same_symbols
#print axioms Yulang.I143.C689.DeclarationRelocation.uniform_invariant
#print axioms Yulang.I143.C689.RelocationAudit.numeric_sites_change
#print axioms Yulang.I143.C689.RelocationAudit.moved_still_returns
