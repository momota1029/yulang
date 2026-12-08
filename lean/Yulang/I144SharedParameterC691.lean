import Yulang.I144LetRowControlC691

/-! Local obligations can be eliminated per use after fixing the outer
valuation. They cannot choose a different valuation for a shared slot. -/
namespace Yulang.I144.C691.SharedParameter
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.ResidualComposition (Packet compile source_models)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open BaseUnionCode (Mask mask)

abbrev tbl := C690.Controls.send.table
def call (b : Inference.Base) : Resolved 1 := .app C690.Controls.send.ast (.lit b)
def pairSource : Resolved 1 := .pair (call .bool) (call .int)
def input : SymbolicEntry.Input 1 := ⟨tbl,pairSource⟩
def program : Program 1 1 := .family input

def first : Packet tbl (call .bool) := (compile tbl (call .bool)).get (by rfl)
def second : Packet tbl (call .int) := (compile tbl (call .int)).get (by rfl)

theorem same_valuation_required (v : Fin 1 → Common.Ty) :
    (∃ out, Typed program v out) ↔
      ((∃ out, C690.FamilySemantics.Typed tbl (call .bool) v out) ∧
       (∃ out, C690.FamilySemantics.Typed tbl (call .int) v out)) := by
  have joint := source_models (C690.ResidualComposition.pair first second) v
  exact joint.trans (and_congr (source_models first v).symm (source_models second v).symm)

def boolMask : Fin 1 → Mask := fun _ => mask [.bool]
def intMask : Fin 1 → Mask := fun _ => mask [.int]
def bothMask : Fin 1 → Mask := fun _ => mask [.bool,.int]

theorem first_individually :
    (validate ⟨tbl,call .bool⟩ boolMask (run (Program.family (s := 1) ⟨tbl,call .bool⟩))).label = "checked" := rfl

theorem second_individually :
    (validate ⟨tbl,call .int⟩ intMask (run (Program.family (s := 1) ⟨tbl,call .int⟩))).label = "checked" := rfl

theorem joint_at_bool_empty : (validate input boolMask (run program)).label = "empty here" := rfl
theorem joint_at_int_empty : (validate input intMask (run program)).label = "empty here" := rfl
theorem joint_at_union_checked : (validate input bothMask (run program)).label = "checked" := rfl

end Yulang.I144.C691.SharedParameter
