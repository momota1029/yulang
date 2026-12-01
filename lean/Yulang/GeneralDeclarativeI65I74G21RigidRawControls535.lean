import Yulang.GeneralDeclarativeI65I74G21RigidRawFootprint535
import Yulang.GeneralDeclarativeI65I74ExactEscape410

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65.I72.List410 (ExactEscapeWire checkExactEscape exact_escape_preserves_alias_side410 exact_escape_refutes_raw_root_K2410)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeGraphRows321 (observed structural shapeOf literal_head)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeInspect321 (Visit PatternK2)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativePriority321 (RootRecurs)

def coverRigidAt (w : ExactEscapeWire) (key ordinal physical : Nat) (row : Equation) : Bool :=
  match shapeOf row.right with
  | some (.nominal k xs) =>
    if w.side row.left = 0 ∧ k = key then
      match xs[ordinal]? with
      | some actual => decide (actual = physical)
      | none => true
    else true
  | _ => true

theorem exact_rigid_alias_cover_reads_the_declared_operand_position
    {raw : GeneralDeclarativeHead320.State} {root key ordinal physical : Nat} {w : ExactEscapeWire}
    (safe : checkExactEscape raw root w = true)
    (all : raw.equations.all (coverRigidAt w key ordinal physical) = true) :
    ∀ children, structural raw root (.nominal key children) →
      ∀ child, children[ordinal]? = some child → child = physical := by
  intro children shape child ordinalAt
  obtain ⟨author,link,exp,row,decode⟩ := shape
  have rootZero := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp safe).1).2
  have authorZero := (exact_escape_preserves_alias_side410 safe link).symm.trans rootZero
  have seen := List.all_eq_true.mp all ⟨author,exp⟩ row
  simpa [coverRigidAt,decode,authorZero,ordinalAt] using seen

namespace Actual

def ignoredLoop : Equation := ⟨12,.nominal 9 [.variable 12]⟩
def rigidLoop : Equation := ⟨15,.nominal 9 [.variable 15]⟩
def rawWith (tail : Equation) : GeneralDeclarativeHead320.State :=
  {rawProjectionState.current.ordinary with equations := [rawParent,rawLeaf,tail]}

def safeRoot : ExactEscapeWire :=
  ⟨List.range 16,List.ofFn (fun i : Fin 16 => if i.val = 1 then 0 else
    if i.val ∈ [5,11,12,15] then 1 else 2)⟩

def safeRigid : ExactEscapeWire :=
  ⟨List.range 16,List.ofFn (fun i : Fin 16 => if i.val = 15 then 0 else 2)⟩

private theorem actualRawParent (tail : Equation) :
    structural (rawWith tail) 1 (.nominal 9 [5,11,12,15]) :=
  literal_head (s := rawWith tail)
    (exp := .nominal 9 [.variable 5,.variable 11,.variable 12,.variable 15])
    (show rawParent ∈ (rawWith tail).equations from List.mem_cons_self) rfl

private theorem projectedOther :
    ∀ j p, j ≠ 3 →
      ([.variable 6,.variable 10,.variable 11,.primitive (.scalar .int) []] : List Expr)[j]? = some p →
      ∃ n, p = .variable n := by
  intro j p ne h
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have jlen : j < 4 := lt
  have casesAt : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesAt with rfl|rfl|rfl
  · exact ⟨6,(Option.some.inj h).symm⟩
  · exact ⟨10,(Option.some.inj h).symm⟩
  · exact ⟨11,(Option.some.inj h).symm⟩

theorem an_uninspected_original_variable_loop_does_not_become_pattern_K2535 :
    AliasCycle (rawWith ignoredLoop) (observed (rawWith ignoredLoop)) 12 ∧
      ¬ PatternK2 (rawWith ignoredLoop) 1 projected := by
  have rootClear : checkExactEscape (rawWith ignoredLoop) 1 safeRoot = true := by decide +kernel
  have leafClear : checkExactEscape (rawWith ignoredLoop) 15 safeRigid = true := by decide +kernel
  have cover : (rawWith ignoredLoop).equations.all (coverRigidAt safeRoot 9 3 15) = true := by decide +kernel
  constructor
  · refine ⟨12,12,⟨.nominal 9 [12],?_,List.mem_cons_self⟩,.refl _,alias_refl _⟩
    exact literal_head (s := rawWith ignoredLoop) (exp := .nominal 9 [.variable 12])
      (show ignoredLoop ∈ (rawWith ignoredLoop).equations from by decide +kernel) rfl
  · rintro ⟨site,vis,loop⟩
    have listed : site = 1 ∨ site = 15 :=
      (exact_one_rigid_raw_footprint (i := 3) (base := .int)
        rfl projectedOther ⟨[5,11,12,15],actualRawParent _,rfl⟩
        (exact_rigid_alias_cover_reads_the_declared_operand_position rootClear cover) site).mp vis
    rcases listed with rfl|rfl
    · exact exact_escape_refutes_raw_root_K2410 rootClear loop
    · exact exact_escape_refutes_raw_root_K2410 leafClear loop

theorem the_actual_rigid_child_can_have_K2_without_a_recursive_root535 :
    ¬ RootRecurs (rawWith rigidLoop) q.demand ∧ PatternK2 (rawWith rigidLoop) 1 projected := by
  have rootClear : checkExactEscape (rawWith rigidLoop) 1 safeRoot = true := by decide +kernel
  constructor
  · rintro ⟨arg,inDemand,rec⟩
    change arg ∈ [⟨1,3,2⟩] at inDemand
    cases List.mem_singleton.mp inDemand
    exact exact_escape_refutes_raw_root_K2410 rootClear rec
  · refine ⟨15,.nominal (i := 3) (actualRawParent _) rfl rfl (.here .primitive),?_⟩
    refine ⟨15,15,⟨.nominal 9 [15],?_,List.mem_cons_self⟩,.refl _,alias_refl _⟩
    exact literal_head (s := rawWith rigidLoop) (exp := .nominal 9 [.variable 15])
      (show rigidLoop ∈ (rawWith rigidLoop).equations from by decide +kernel) rfl

end Actual
end Yulang.G21OriginalKind535
