import Yulang.I143FamilyBundle689
import Audit.I143C689StructuredKeys

namespace Yulang.I143.C689.FamilyBundleAudit
open Yulang.I143.C687
open Yulang.I143.C688
open Yulang.I143.C689.SymbolicAudit (A B C)
open FamilyBundle
open Common (Ty)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)

def table := [A,B,A,B,C]
def L := SymbolicEntry.author ⟨2,0⟩
def R := SymbolicEntry.author ⟨3,1⟩
def expression : Resolved 1 := .pair L R
def expected := Scheme.pair (.leaf ⟨A,⟨2,0⟩,L⟩) (.leaf ⟨B,⟨3,1⟩,R⟩)
def bad : Resolved 1 := .pair L (SymbolicEntry.author ⟨3,0⟩)

theorem original_two_families_return : infer table expression = .ready expected := rfl
theorem actual_split_leaf_stays_pending : infer table bad = .pending bad := rfl

theorem distinct_keys_after_values :
    (StructuredKeys.specialise StructuredAudit.pairVal A).key ≠
      (StructuredKeys.specialise StructuredAudit.pairVal B).key := by decide

theorem pure_pair_layer_exact (v : Fin 2 → Ty) (key : SymbolicCenter.Ref 2 → Nat) (c : Computation) :
    CommonEffectRecursiveSource.Typing (semantics table v key) [] expression.embed c ↔
    Comp.le Common.model (principal v key expected) c :=
  actual_return_exact table expression expected original_two_families_return v key c

end Yulang.I143.C689.FamilyBundleAudit
#print axioms Yulang.I143.C689.FamilyBundle.compile_complete
#print axioms Yulang.I143.C689.FamilyBundle.raw_model_exact
#print axioms Yulang.I143.C689.FamilyBundle.infer_exact
#print axioms Yulang.I143.C689.FamilyBundle.actual_return_exact
#print axioms Yulang.I143.C689.FamilyBundleAudit.original_two_families_return
#print axioms Yulang.I143.C689.FamilyBundleAudit.actual_split_leaf_stays_pending
#print axioms Yulang.I143.C689.FamilyBundleAudit.pure_pair_layer_exact
