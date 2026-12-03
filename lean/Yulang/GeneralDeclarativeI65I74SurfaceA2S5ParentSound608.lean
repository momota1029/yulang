import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ParentWrite608

/-! A successful file-first parent post-write read certifies the
original source without being handed a prepared state or a plan. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5

theorem successful_original_settlement_recovers_fitted_context
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {x : PostedLiteral} {v : WhereValue}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (run : readSettlement b q = some (x,v)) :
    ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      PreHead.Ground.readSoleOrdinaryChild b q = some x.input.child ∧ ExactSettlement b f q c p x v := by
  cases childRead : PreHead.Ground.readSoleOrdinaryChild b q with
  | none =>
    have noInput : readInputs b q = none := by simp [readInputs,childRead]
    have noWrite : writeAndRead b q = none := by simp [writeAndRead,noInput]
    simp [readSettlement,readAfterWrite,noWrite] at run
  | some child =>
    obtain ⟨p,ss,x0,r,roster,ex,_,sameChild,_,_,fixed⟩ :=
      unchanged_scoped_original_post_where_holds b f q c child auth call childRead
    cases value : settleReadback r with
    | none =>
      rw [value] at fixed
      rw [fixed.1] at run
      contradiction
    | some result =>
      rw [value] at fixed
      obtain ⟨sameX,sameV⟩ := Prod.mk.inj (Option.some.inj (fixed.1.symm.trans run))
      subst x0
      subst result
      exact ⟨p,ss,roster,ex,by rw [sameChild],fixed.2⟩

theorem successful_original_parent_rhs_certifies_written_source
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {plan : ParentRhs}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (run : readParentRhs b q = some plan) :
    ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      ExactParentRhs b f q c p plan := by
  cases settle : readSettlement b q with
  | none => simp [readParentRhs,settle] at run
  | some settled =>
    obtain ⟨x,v⟩ := settled
    obtain ⟨p,ss,roster,ex,childRead,exactWhere⟩ :=
      successful_original_settlement_recovers_fitted_context auth call settle
    obtain ⟨w,row,_,demand,rowAt,_,_,_,_,_,_⟩ := exactWhere.clause
    obtain ⟨other,pre,_,_,_,receipt,_⟩ := demand
    have sameRow := Option.some.inj (pre.sameTypedRow.symm.trans rowAt)
    subst other
    obtain ⟨d,loc,_⟩ := receipt.body
    have parentAt : atStmt f x.input.child.demand.parent.implOwner = some (.impl d) := by simp [atStmt,loc]
    cases own : d.output with
    | none =>
      obtain ⟨other,loc',desc,_⟩ := pre.root.payload.written
      have otherAt : atStmt f x.input.child.demand.parent.implOwner = some (.impl other) := by
        simp [atStmt,loc']
      have same := Stmt.impl.inj (Option.some.inj (otherAt.symm.trans parentAt))
      subst other
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,output⟩ := desc
      rw [S3.WrittenAssociated,own] at output
      simp [readParentRhs,settle,roster,rowAt,output] at run
    | some o =>
      obtain ⟨actual,read,_,_,truth⟩ :=
        the_actual_parent_rhs_uses_its_own_settled_clause_and_original_reservation
          auth call roster ex settle exactWhere childRead parentAt own
      have same := Option.some.inj (read.symm.trans run)
      subst actual
      exact ⟨p,ss,roster,ex,truth⟩

theorem successful_original_parent_post_write_certifies_the_two_rows
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {result : PostedParent}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (run : readParentAfterWrite b q = some result) :
    ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      ExactParentPost b f q c p result := by
  cases plan : readParentRhs b q with
  | none => simp [readParentAfterWrite,plan] at run
  | some rhs =>
    obtain ⟨p,ss,roster,ex,source⟩ := successful_original_parent_rhs_certifies_written_source auth call plan
    obtain ⟨out,read,_,post⟩ := actual_original_parent_write_has_a_fitted_two_row_readback roster ex plan source
    have same := Option.some.inj (read.symm.trans run)
    subst out
    exact ⟨p,ss,roster,ex,post⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
