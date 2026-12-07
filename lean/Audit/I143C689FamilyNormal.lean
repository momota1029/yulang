import Yulang.I143FamilyNormal689
import Audit.I143C689PlanGround

namespace Yulang.I143.C689.FamilyNormalAudit
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Plan Leaf)
open FamilyNormal
open FamilyComponents (labels)
open Yulang.I141.C675 (Resolved)

def ref (i : Fin 4) : SymbolicCenter.Ref 4 := ⟨71,i⟩
def bad : SymbolicCenter.Ref 4 := ⟨72,2⟩
def clause1 : Leaf 4 := ⟨⟨⟨0,1⟩,ref 0,ref 1⟩,.literal .bool⟩
def clause2 : Leaf 4 := ⟨⟨⟨1,2⟩,ref 1,ref 2⟩,.literal .int⟩
def chain := Plan.pair (.leaf clause1) (.leaf clause2)
def malformed := Plan.pair (.leaf clause1) (.leaf ⟨⟨⟨1,2⟩,ref 1,bad⟩,.literal .int⟩)
def written : Resolved 1 := .pair clause1.source clause2.source
def table : List (SymbolicCenter.Ref 4) := [ref 0,ref 1,ref 2,ref 3]

theorem actual_pending :
    FamilyPlanEntry.infer table written = .pending written chain := rfl

#guard labels (edges chain) 0 == labels (edges chain) 2
#guard labels (edges chain) 0 != labels (edges chain) 3
#guard idCheck chain && !(idCheck malformed)

theorem chain_is_sat : FamilyObligations.obligations (bound chain) chain :=
  witness_without_captures chain ((id_check chain).mp rfl)

theorem both_literals_flow_along_two_edges :
    bound chain 0 = .union (.base .bool) (.union (.base .int) .bottom) ∧
    bound chain 2 = bound chain 0 := ⟨rfl,rfl⟩

theorem distinct_decl_impossible :
    ¬ ∃ v, FamilyObligations.obligations v malformed := by
  intro existsModel
  have bad := (feasible_without_captures malformed).mp existsModel
  change false = true at bad
  contradiction

end Yulang.I143.C689.FamilyNormalAudit
#print axioms Yulang.I143.C689.FamilyComponents.labels_exact
#print axioms Yulang.I143.C689.FamilyComponents.same_class_for_any_order
#print axioms Yulang.I143.C689.FamilyNormal.lower_iff_sites
#print axioms Yulang.I143.C689.FamilyNormal.joins_exact
#print axioms Yulang.I143.C689.FamilyNormal.models
#print axioms Yulang.I143.C689.FamilyNormal.feasible_without_captures
#print axioms Yulang.I143.C689.FamilyNormalAudit.actual_pending
#print axioms Yulang.I143.C689.FamilyNormalAudit.chain_is_sat
#print axioms Yulang.I143.C689.FamilyNormalAudit.both_literals_flow_along_two_edges
#print axioms Yulang.I143.C689.FamilyNormalAudit.distinct_decl_impossible
