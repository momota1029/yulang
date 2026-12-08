import Yulang.I144ResidualExecutionC690

/-! AST changes probe whether the two children retain one common
family argument versus distinct declared centers. The effect contrast
is another AST edit, not a generated-model mutation. -/
namespace Yulang.I144.C690.ResidualControls
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open BaseUnionCode (Mask)

def leaf (i : Nat) : Resolved 1 := SymbolicEntry.author ⟨i,i⟩
def two (second : Nat) : Resolved 1 :=
  .pair (.app (leaf 0) (.lit .bool)) (.app (leaf second) (.lit .int))

def sharedTable : List (SymbolicCenter.Ref 1) := [⟨71,0⟩]
def splitTable : List (SymbolicCenter.Ref 2) := [⟨71,0⟩,⟨72,1⟩]
def atShared (b : List Inference.Base) : Fin 1 → Mask := fun _ => BaseUnionCode.mask b
def atSplit (a b : List Inference.Base) (k : Fin 2) : Mask :=
  if k.val = 0 then BaseUnionCode.mask a else BaseUnionCode.mask b

def same : Resolved 1 := two 0
def different : Resolved 1 := two 1
def nestedCall : Resolved 1 := .app (leaf 0) (.app (leaf 0) (.lit .bool))
def wrongHead : Resolved 1 := .pair (.app (leaf 0) (.lit .bool))
  (.app (SymbolicEntry.author ⟨0,1⟩) (.lit .int))

theorem checked_shared_jointly :
    (ResidualExecution.run sharedTable same (atShared [.bool,.int])).label = "checked" := by rfl

theorem shared_cannot_choose_by_use :
    (ResidualExecution.run sharedTable same (atShared [.bool])).label = "empty here" := by rfl

theorem split_exact_control :
    (ResidualExecution.run splitTable different (atSplit [.bool] [.int])).label = "checked" := by rfl

theorem split_swapping_two_values_is_not_admitted :
    (ResidualExecution.run splitTable different (atSplit [.int] [.bool])).label = "empty here" := by rfl

theorem immediate_effect_cannot_become_a_pure_argument :
    (ResidualExecution.run sharedTable nestedCall (atShared [.bool,.int])).label = "empty here" := by rfl

theorem unknown_nominal_pair_keeps_grounding_pending :
    (ResidualExecution.run sharedTable (.app (leaf 0) (.pair (.lit .bool) (.lit .int)))
      (atShared [.bool,.int])).label = "valuation pending" := by rfl

theorem different_resolved_operation_keeps_source_pending :
    (ResidualExecution.run splitTable wrongHead (atSplit [.bool] [.int])).label = "source pending" := by rfl

def pairedIR : ResidualComposition.Packet splitTable different :=
  (ResidualComposition.compile splitTable different).get (by decide)

theorem pair_with_different_heads_retains_both (v : Fin 2 → Common.Ty) :
    (pairedIR.ir.read v).2 (71,[0]) ∧ (pairedIR.ir.read v).2 (72,[0]) := by
  have one : Yulang.I143.C680.FreeAxisFamily.row 71 (71,[0]) :=
    ⟨Directed.raw (n := 1) 71,List.mem_cons_self,rfl⟩
  have two : Yulang.I143.C680.FreeAxisFamily.row 72 (72,[0]) :=
    ⟨Directed.raw (n := 1) 72,List.mem_cons_self,rfl⟩
  exact ⟨Or.inl (Or.inr one),Or.inr (Or.inr two)⟩

end Yulang.I144.C690.ResidualControls
