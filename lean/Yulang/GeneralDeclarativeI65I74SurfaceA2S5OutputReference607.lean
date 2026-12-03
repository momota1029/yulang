import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputClaim607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputSourceWitness607

/-! Bridge the original source reference's ground child choice to the
actual post-write result, without assuming a selected dictionary. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (Located key)
open PreHead PreHead.Ground

private theorem reference_child_position_inverts_to_the_written_filters
    {f : File} {c : Call} {root leaf : Entry}
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩) :
    ∃ (j : Nat) (r : Role) (w : Where) (n t : String),
      I116.eligibleRoles f c = [(j,r)] ∧
      (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) = [root] ∧
      root.declaration.whereClause = some w ∧ c.operand = .variant n t ∧
      ordinaryChildFilter f w n = [leaf] := by
  unfold I116.sourceHeadPick at pick
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at pick
  | cons h tail =>
    cases tail with
    | cons k rest => simp [roles] at pick
    | nil =>
      obtain ⟨j,r⟩ := h
      cases roots : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) with
      | nil => simp [roles,roots] at pick
      | cons immediate rest =>
        cases rest with
        | cons competitor later => simp [roles,roots] at pick
        | nil =>
          cases clauses : immediate.declaration.whereClause with
          | none => simp [roles,roots,clauses] at pick
          | some w =>
            cases arg : c.operand with
            | recCall n m => simp [roles,roots,clauses,arg] at pick
            | variant n t =>
              cases leaves : (I116.authoredEntries f).filter
                  (fun a => a.declaration.role == w.role && a.declaration.head == .named n) with
              | nil => simp [roles,roots,clauses,arg,leaves] at pick
              | cons unique more =>
                cases more with
                | cons next later => simp [roles,roots,clauses,arg,leaves] at pick
                | nil =>
                  simp [roles,roots,clauses,arg,leaves] at pick
                  obtain ⟨rfl,rfl⟩ := pick
                  exact ⟨j,r,w,n,t,rfl,roots,clauses,rfl,leaves⟩

/-- Every actual independent I116 ground child pick reaches a fitted
literal child write and exact post-write readback in this stage. -/
theorem independent_ground_child_pick_reaches_original_fitted_post_write
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root leaf : Entry}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩) :
    ∃ p ss posted result, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readAfterWrite b q = some (posted,result) ∧
      ExactPostedLiteral b f q c p posted ∧ ExactOutputReadback f p posted result := by
  obtain ⟨j,r,w,n,t,roles,roots,clause,operand,leaves⟩ :=
    reference_child_position_inverts_to_the_written_filters pick
  obtain ⟨child,read⟩ := original_ground_singleton_reference_supplies_a_computed_child
    auth call roles roots clause operand leaves
  obtain ⟨p,ss,posted,result,roster,exactRoster,ran,_,fit,value⟩ :=
    original_call_compares_only_its_actual_post_write_value auth call read
  exact ⟨p,ss,posted,result,roster,exactRoster,ran,fit,value⟩

private theorem exact_ground_candidate_of_source_filter
    {f : File} {i : Nat} {n t : String} {a : Attempt} {req : Where}
    (atEnum : atStmt f i = some (.enum n t))
    (direct : WrittenAttempt f req a) (exactHead : a.expected = .rigid (key i)) :
    ∃ e ∈ ordinaryChildFilter f req n, e.source = a.implOwner ∧ e.ordinal = a.implOrdinal := by
  obtain ⟨d,atSource,sameRole,rank,expected⟩ := direct
  have writtenHead : d.head = .named n := by
    cases h : d.head with
    | list v => simp [WrittenExpected,h,exactHead] at expected
    | named m =>
      rw [h] at expected
      obtain ⟨j,tt,otherEnum,tag⟩ := expected
      have sj : key i = key j := ExpectedHead.rigid.inj (exactHead.symm.trans tag)
      have ji : i = j := by simpa [key] using sj
      subst j
      exact congrArg SurfaceA1Goal570.Head.named
        (Stmt.enum.inj (Option.some.inj (otherEnum.symm.trans atEnum))).1
  obtain ⟨loc,atRow,tag⟩ := Option.map_eq_some_iff.mp atSource
  have hit : f.rows[a.implOwner]? = some (⟨loc.span,.impl d⟩ : Located Stmt) := by
    cases loc
    simp_all
  let e : Entry := ⟨I116.priorImplCount f a.implOwner,a.implOwner,loc.span,d⟩
  have mem : e ∈ I116.authoredEntries f :=
    List.mem_filterMap.mpr ⟨a.implOwner,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1,
      S3.written_impl_entry_at hit⟩
  exact ⟨e,List.mem_filter.mpr ⟨mem,by simp [e,sameRole,writtenHead]⟩,rfl,rank.symm⟩

/-- The actual checked writer, not a later output-based tie break,
is the same physical child used by the independent source reference. -/
theorem verified_post_write_uses_the_independent_original_child_ordinal
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root leaf : Entry}
    {posted : PostedLiteral} {result : OutputReadback}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩)
    (accepted : checkOutputClaim b q (posted,result) = true) :
    posted.input.child.attempt.implOwner = leaf.source ∧ posted.input.child.attempt.implOrdinal = leaf.ordinal := by
  obtain ⟨j,r,w,n,t,roles,roots,clause,operand,leaves⟩ :=
    reference_child_position_inverts_to_the_written_filters pick
  obtain ⟨j',parentAt,ordinaryRoot,_⟩ := independent_i116_pick_supplies_its_direct_written_root_seat pick
  obtain ⟨p,ss,_,_,ready,_⟩ := accepted_original_output_claim_has_its_actual_post_write_meaning auth call accepted
  obtain ⟨parent,_,_,demand,_,_,_,_⟩ := ready.source.clause
  have snapshot := demand
  obtain ⟨row,pre,_,_,_,whereSite,_⟩ := snapshot
  have parentIn := (pre.exactRoster.membership _).mpr ordinaryRoot
  have parentEq : (⟨j',root.source,root.ordinal⟩ : Seat) = posted.input.child.demand.parent := by
    simpa using parentIn
  have owner : root.source = posted.input.child.demand.parent.implOwner :=
    congrArg Seat.implOwner parentEq
  obtain ⟨d,loc,whereAt⟩ := whereSite.body
  have atD : atStmt f posted.input.child.demand.parent.implOwner = some (.impl d) := by simp [atStmt,loc]
  rw [← owner] at atD
  have sameImpl := Stmt.impl.inj (Option.some.inj (parentAt.symm.trans atD))
  subst d
  have whereEq := Option.some.inj (whereAt.symm.trans clause)
  subst parent
  have computed := output_claim_checker_recomputes_the_exact_file_result.mp accepted
  have existsChild : ∃ child, readSoleOrdinaryChild b q = some child := by
    cases hit : readSoleOrdinaryChild b q with
    | none =>
      have nil : readInputs b q = none := by simp [readInputs,hit]
      have noWrite : writeAndRead b q = none := by simp [writeAndRead,nil]
      simp [readAfterWrite,noWrite] at computed
    | some child => exact ⟨child,rfl⟩
  obtain ⟨child,childAt⟩ := existsChild
  obtain ⟨_,_,post,observed,_,_,ran,sameChild,_,_⟩ :=
    original_call_compares_only_its_actual_post_write_value auth call childAt
  have samePost : post = posted := congrArg Prod.fst (Option.some.inj (ran.symm.trans computed))
  have readActual : readSoleOrdinaryChild b q = some posted.input.child := by
    rw [← samePost,sameChild]
    exact childAt
  obtain ⟨_,_,w',i,k,port,_,_,_,_,readHead,exactHead,_,whereDemand,_,direct,rigid,_,_⟩ :=
    computed_child_receipt_certifies_its_own_written_payload auth call readActual
  have another := whereDemand
  obtain ⟨_,_,_,_,_,physical,_⟩ := another
  obtain ⟨d',loc',whereAt'⟩ := physical.body
  have atD' : atStmt f posted.input.child.demand.parent.implOwner = some (.impl d') := by simp [atStmt,loc']
  rw [← owner] at atD'
  have sameD := Stmt.impl.inj (Option.some.inj (parentAt.symm.trans atD'))
  subst d'
  have sameW := Option.some.inj (clause.symm.trans whereAt')
  subst w'
  rw [readHead] at exactHead
  obtain ⟨_,_,_,enumAt,actualOperand,ctor,_,_⟩ := exactHead
  obtain ⟨sameN,sameT⟩ := SurfaceA1Goal570.Operand.variant.inj (actualOperand.symm.trans operand)
  have found := exact_ground_candidate_of_source_filter
    (by simpa only [sameN,sameT] using enumAt) direct (rigid.trans (congrArg ExpectedHead.rigid ctor))
  rw [leaves] at found
  obtain ⟨e,mem,impl,ord⟩ := found
  have eq := List.mem_singleton.mp mem
  subst e
  exact ⟨impl.symm,ord.symm⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
