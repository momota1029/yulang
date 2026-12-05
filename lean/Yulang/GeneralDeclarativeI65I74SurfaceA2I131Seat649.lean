import Yulang.GeneralDeclarativeI65I74SurfaceA2I131WhereFrames648

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open I125Upper643

/-- A body returned by the old reader is either the actual default
in the declaring role or the actual explicit body of the impl. -/
theorem get_body_written_choice649 {f : Source} {i ri : Nat} {r : Role629}
    {d : Impl629} {o : I122.BodyEvidence} (h : getBody f i ri r d = some o) :
    (o.origin.isDefault = true ∧ r.defaultBody = some (r.method,.string o.text)) ∨
    (o.origin.isDefault = false ∧ d.body = some (r.method,.string o.text)) := by
  have returns : r.returns = "str" := by
    by_cases bad : r.returns = "str"
    · exact bad
    · simp [getBody,bad] at h
  cases rb : r.defaultBody with
  | none =>
    cases db : d.body with
    | none => simp [getBody,returns,rb,db] at h
    | some pair =>
      obtain ⟨m,b⟩ := pair
      cases b with
      | ctor => simp [getBody,returns,rb,db] at h
      | string u =>
        by_cases n : m = r.method
        · subst m
          simp [getBody,returns,rb,db] at h
          subst o
          exact Or.inr ⟨rfl,rfl⟩
        · simp [getBody,returns,rb,db,n] at h
  | some pair =>
    obtain ⟨m,b⟩ := pair
    cases b with
    | ctor => simp [getBody,returns,rb] at h
    | string u =>
      by_cases n : m = r.method
      · subst m
        cases db : d.body with
        | none =>
          simp [getBody,returns,rb,db] at h
          subst o
          exact Or.inl ⟨rfl,rfl⟩
        | some pair =>
          obtain ⟨a,b⟩ := pair
          cases b with
          | ctor => simp [getBody,returns,rb,db] at h
          | string v =>
            by_cases k : a = r.method
            · subst a
              simp [getBody,returns,rb,db] at h
              subst o
              exact Or.inr ⟨rfl,rfl⟩
            · simp [getBody,returns,rb,db,k] at h
      · simp [getBody,returns,rb,n] at h

private theorem body_token_positive649 (text : String) :
    0 < (Body.string text).emit.utf8ByteSize := by
  have q : "\"".utf8ByteSize = 1 := rfl
  simp [Body.emit,String.utf8ByteSize_append,q]

/-- The old metadata site is in the actual declaring role or actual
impl block, with its exact quoted body token, not an inferred row. -/
theorem metadata_inside_partition649 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {s : Seat2} {d : Impl2} {r : Role2}
    (impl : f.rows[s.owner]? = some (.impl d))
    (decl : f.rows[s.roleRow]? = some (.role r)) (arity : r.arity = 2)
    {b : I122.BodyEvidence} (h : meta2WithUniqueMembersI124 f s = some b) :
    AtProjectedBlock p b.origin.site := by
  unfold meta2WithUniqueMembersI124 at h
  have ra : roleAt2 f s.roleRow = some r := by simp [roleAt2,decl]
  simp only [impl,ra,Option.bind_eq_bind,Option.bind_some] at h
  obtain ⟨o,body,run⟩ := Option.bind_eq_some_iff.mp h
  split at run
  · contradiction
  · cases Option.some.inj run
    rcases get_body_written_choice649 body with ⟨df,written⟩|⟨df,written⟩
    · let ls := [r.header] ++ r.declaration.types.map typeLine ++ [r.signature]
      let front := "    our x." ++ r.declaration.method ++ " y = "
      let tok := (Body.string o.text).emit
      have layout : (Row2.role r).emit =
          String.intercalate "\n" (ls ++ [front ++ tok ++ ""]) := by
        simp [Row2.emit,Role2.emit,ls,front,tok,written,arity,multiBodyLine,List.append_assoc]
      simpa [asOldBodySite,roleToken646,df,ls,front,tok] using
        role_token_inside_partition648 frame decl ls front tok "" [] layout (body_token_positive649 _) true
    · let ls := [d.header] ++ d.wheres.map Where2.emit ++ d.outputs.map outLine
      let front := "    our x." ++ r.declaration.method ++ " y = "
      let tok := (Body.string o.text).emit
      have db : d.body = some (r.declaration.method,.string o.text) := written
      have layout : (Row2.impl d).emit =
          String.intercalate "\n" (ls ++ [front ++ tok ++ ""]) := by
        simp [Row2.emit,Impl2.emit,ls,front,tok,db,multiBodyLine,List.append_assoc]
      simpa [asOldBodySite,roleToken646,df,ls,front,tok] using
        role_token_inside_partition648 frame impl ls front tok "" [] layout (body_token_positive649 _) false

/-- Every recorded return derives from the actual owner's traversal;
non-applicable rows have no reached where returns. -/
theorem matched_where_windows649 {p : PackedEntry} {f : Source2}
    (frame : RolePartition648 p f) {xs : List InputSite} {i : Nat} {s : Seat2}
    (ran : matchingSeat f xs i = some s) :
    ∀ ret ∈ s.whereReturns, AtProjectedBlock p ret.bytes := by
  unfold matchingSeat at ran
  obtain ⟨r,row,ran⟩ := Option.bind_eq_some_iff.mp ran
  cases r <;> try contradiction
  rename_i d
  obtain ⟨⟨_,role⟩,_,ran⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at ran
  split at ran
  · contradiction
  split at ran
  · contradiction
  cases Option.some.inj ran
  intro ret h
  split at h
  · exact reached_where_inside_partition648 frame row h
  · contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
