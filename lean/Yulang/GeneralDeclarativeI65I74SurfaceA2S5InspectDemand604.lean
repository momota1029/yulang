import Yulang.GeneralDeclarativeI65I74SurfaceA2S5InspectOrder604
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Erasure602

/-! The lexical demand is stamped from the exact child requirement.
Child head enumeration forgets the associated/output payloads, but
the source boundary still holds their exact original locations. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
open SurfaceA1Goal570 (key itemType)
open S5

theorem exact_written_child_receipt_yields_its_actual_demand_stamp
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    {p : S4.Prepared} {s : Seat} {row : S3.TypedRow} {w : Where}
    (fromOriginal : PreInspectionSource b f q c p s row)
    (receipt : WrittenWhereSeatReceipt b f q s row w) :
    ∃ (stamp : Demand) (cl : GeneralDeclarations.Clause) (out : GeneralDeclarations.Equation)
      (childOwner : Nat) (childRole : Role),
      WrittenDemand b f q c p stamp w ∧
      row.declaration.requirements = [cl] ∧
      cl.arguments = [.var (key s.implOwner)] ∧ cl.outputs = [out] ∧
      S3.RoleAt f w.role childOwner childRole ∧
      stamp = ⟨q,s,cl.role,key s.implOwner,itemType q,cl.id,out.id⟩ := by
  obtain ⟨j,r,cl,out,mark,role,req,clRole,args,outs,_,_⟩ := receipt.typed
  let d : Demand := ⟨q,s,cl.role,key s.implOwner,itemType q,cl.id,out.id⟩
  exact ⟨d,cl,out,j,r,⟨row,fromOriginal,rfl,rfl,rfl,receipt,
    j,r,cl,out,role,clRole,req,rfl,outs,rfl⟩,req,args,outs,role,rfl⟩

def headFromOrdinaryFootprint (role : Nat) (v : RowFootprint) : Option HeadCoordinate :=
  if v.2.2.1 == role then (headPattern v.2.2.2).map (fun h => (v.1,v.2.1,h)) else none

theorem child_heads_factor_through_source_ordinary_footprint
    (role : Nat) (rows : List S3.TypedRow) :
    collectChildHeads rows role =
      (rows.map ordinaryRowFootprint).filterMap (headFromOrdinaryFootprint role) := by
  simp only [collectChildHeads,List.filterMap_map]
  rfl

theorem unchanged_ordinary_child_footprint_preserves_head_attempts_even_if_outputs_change
    {role : Nat} {rows rows' : List S3.TypedRow}
    (same : rows.map ordinaryRowFootprint = rows'.map ordinaryRowFootprint) :
    collectChildHeads rows role = collectChildHeads rows' role := by
  simp only [child_heads_factor_through_source_ordinary_footprint,same]

theorem computed_head_mark_iff_direct_written_attempt_and_truth
    {f : File} {w : Where} {j : Nat} {role : Role} {rows : List S3.TypedRow}
    (scope : SyntaxScope f) (child : S3.RoleAt f w.role j role)
    (table : S3.ExactTable f rows) (outer : OuterRead) (a : Attempt) :
    a ∈ (collectChildHeads rows (key j)).map
       (fun (i,ord,h) => (⟨i,ord,h,compareOuter outer h⟩ : Attempt)) ↔
    WrittenAttempt f w a ∧ CorrectMark outer a := by
  cases a with
  | mk i ord head truth =>
    constructor
    · intro present
      obtain ⟨⟨k,jj,h⟩,entry,eq⟩ := List.mem_map.mp present
      have id := Attempt.mk.inj eq
      obtain ⟨rfl,rfl,rfl,rfl⟩ := id
      exact ⟨(child_role_typed_roster_reads_exactly_its_written_ordinary_attempts scope child table _ _ _).mp entry,
        (local_comparison_has_the_unique_boolean_truth_mark _ _).mpr rfl⟩
    · rintro ⟨direct,correct⟩
      have mark := (local_comparison_has_the_unique_boolean_truth_mark _ _).mp correct
      change truth = compareOuter outer head at mark
      subst truth
      exact List.mem_map.mpr ⟨(i,ord,head),
        (child_role_typed_roster_reads_exactly_its_written_ordinary_attempts scope child table _ _ _).mpr direct,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect
