import Yulang.GeneralDeclarativeI65I74SurfaceA2I131UseFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

/-- Literal reached where clause sits inside its actual impl block,
independent of whether the final election is K2, ambiguity or selection. -/
theorem where_clause_inside_partition648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {i k : Nat} {d : Impl2} {w : Where2}
    (impl : f.rows[i]? = some (.impl d)) (clause : d.wheres[k]? = some w) :
    AtProjectedBlock p (whereSite2 f i d k w) := by
  let ls := [d.header] ++ (d.wheres.take k).map Where2.emit
  let tail := (d.wheres.drop (k+1)).map Where2.emit ++ d.outputs.map outLine ++
    d.body.toList.map multiBodyLine
  have decomp : d.wheres = d.wheres.take k ++ w :: d.wheres.drop (k+1) := by
    have h := List.take_append_drop (k+1) d.wheres
    rw [List.take_add_one,clause] at h
    simpa [List.append_assoc] using h.symm
  have mapEq : d.wheres.map Where2.emit =
      (d.wheres.take k).map Where2.emit ++ w.emit :: (d.wheres.drop (k+1)).map Where2.emit := by
    simpa only [List.map_append,List.map_cons] using congrArg (List.map Where2.emit) decomp
  have layout : (Row2.impl d).emit = String.intercalate "\n" (ls ++ ("" ++ w.emit ++ "")::tail) := by
    simp only [Row2.emit,Impl2.emit,mapEq,ls,tail,List.append_assoc,List.cons_append,
      String.empty_append,String.append_empty]
  have pos : 0 < w.emit.utf8ByteSize := by
    have z : "    where ".utf8ByteSize = 10 := rfl
    simp [Where2.emit,z]
    omega
  exact role_token_inside_partition648 frame impl ls "" w.emit "" tail layout pos false

/-- Every return event constructed by the old actual where traversal
references an authored where line at the same owner. -/
theorem reached_where_inside_partition648 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {i : Nat} {d : Impl2} {captures : List Captured}
    (impl : f.rows[i]? = some (.impl d)) {e : WhereReturn}
    (hit : e ∈ reachedWhere f i d captures) : AtProjectedBlock p e.bytes := by
  unfold reachedWhere at hit
  obtain ⟨⟨w,k⟩,member,ev⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨a,j⟩,_,result⟩ := List.mem_filterMap.mp ev
  have row : d.wheres[k]? = some w := List.mk_mem_zipIdx_iff_getElem?.mp member
  cases eq : resolveWhereArg captures a with
  | none => simp [eq] at result
  | some s =>
    cases s <;> simp [eq] at result
    subst e
    exact where_clause_inside_partition648 frame impl row

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
