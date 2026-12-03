import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputCompare607

/-! Original-file checking of the actual post-write decision, with
no outside assignment or raw Packet accepted as evidence. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open PreHead.Ground

def checkOutputClaim (b : ByteArray) (q : Nat) (claim : PostedLiteral × OutputReadback) : Bool :=
  readAfterWrite b q == some claim

theorem output_claim_checker_recomputes_the_exact_file_result
    {b : ByteArray} {q : Nat} {claim : PostedLiteral × OutputReadback} :
    checkOutputClaim b q claim = true ↔ readAfterWrite b q = some claim := by
  simp [checkOutputClaim]

private theorem a_post_write_claim_has_a_computed_ordinary_child
    {b : ByteArray} {q : Nat} {claim : PostedLiteral × OutputReadback}
    (read : readAfterWrite b q = some claim) :
    ∃ child, readSoleOrdinaryChild b q = some child := by
  cases childEq : readSoleOrdinaryChild b q with
  | none =>
    have noInputs : readInputs b q = none := by simp [readInputs,childEq]
    have noWrite : writeAndRead b q = none := by simp [writeAndRead,noInputs]
    simp [readAfterWrite,noWrite] at read
  | some child => exact ⟨child,rfl⟩

/-- A valid file-first claim supplies the actual fitted post-write
model and its observation, including a late *negative* comparison. -/
theorem accepted_original_output_claim_has_its_actual_post_write_meaning
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {x : PostedLiteral} {result : OutputReadback}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : checkOutputClaim b q (x,result) = true) :
    ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      ExactPostedLiteral b f q c p x ∧ ExactOutputReadback f p x result := by
  have computed := output_claim_checker_recomputes_the_exact_file_result.mp accepted
  obtain ⟨child,h⟩ := a_post_write_claim_has_a_computed_ordinary_child computed
  obtain ⟨p,ss,x',result',roster,exactRoster,ran,_,written,readback⟩ :=
    original_call_compares_only_its_actual_post_write_value auth call h
  obtain ⟨sameX,sameR⟩ := Prod.mk.inj (Option.some.inj (ran.symm.trans computed))
  subst x'
  subst result'
  exact ⟨p,ss,roster,exactRoster,written,readback⟩

theorem accepted_post_write_claim_cannot_replay_at_another_original_call
    {b : ByteArray} {f : File} {q q' : Nat} {c c' : Call} {x : PostedLiteral} {result : OutputReadback}
    (auth : AuthoredFile b f) (thisCall : CallAt f q c) (otherCall : CallAt f q' c')
    (different : q ≠ q') (accepted : checkOutputClaim b q (x,result) = true) :
    checkOutputClaim b q' (x,result) = false := by
  cases decide' : checkOutputClaim b q' (x,result) with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,written,_⟩ :=
      accepted_original_output_claim_has_its_actual_post_write_meaning auth thisCall accepted
    obtain ⟨_,_,_,_,other,_⟩ :=
      accepted_original_output_claim_has_its_actual_post_write_meaning auth otherCall decide'
    exact False.elim (different (written.sameCall.symm.trans other.sameCall))


/-- Compare in the fitted assignment first, and then identify both
closed constructors with the independently written enum names. -/
theorem checked_closed_output_agrees_iff_original_enum_names_agree
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {x : PostedLiteral}
    {actual expected : Nat} {flag : Bool}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : checkOutputClaim b q (x,.closed actual expected flag) = true) :
    ∃ (p : Prepared) (w : Where) (d : Impl) (o : Output) (a e : String),
      WrittenDemand b f q c p x.input.child.demand w ∧
      f.rows[x.input.child.attempt.implOwner]? =
        some (⟨x.input.child.row.span,.impl d⟩ : SurfaceA1Goal570.Located Stmt) ∧
      d.output = some o ∧ o.rhs = .named a ∧ w.expected = .named e ∧
      (flag = true ↔ a = e) := by
  obtain ⟨p,_,_,_,written,readback⟩ :=
    accepted_original_output_claim_has_its_actual_post_write_meaning auth call accepted
  obtain ⟨_,term,checked⟩ := readback
  obtain ⟨w,_,_,demand,_,_,_,piece⟩ := written.source.clause
  obtain ⟨d,o,a,i,leafAt,_,owns,literal,enumA,_,_,ctor⟩ := written.source.literal
  cases wanted : w.expected with
  | outVar bind => simp [S3.WrittenPiece,wanted,term] at piece
  | named e =>
    rw [wanted] at piece
    obtain ⟨j,enumE,encoded⟩ := piece
    have expect : expected = SurfaceA1Goal570.key j :=
      GeneralDeclarationPatterns.Pattern.app.inj (term.symm.trans encoded) |>.1
    have postVal : (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
        CommonNominalFullCarrier.nominal (SurfaceA1Goal570.key i) [] := by
      simp [overwriteLiteral,ctor] <;> rfl
    refine ⟨p,w,d,o,a,e,demand,leafAt,owns,literal,wanted,?_⟩
    obtain ⟨ta,atA⟩ := enumA
    obtain ⟨te,atE⟩ := enumE
    constructor
    · intro yes
      have sameType := (checked.mp yes)
      rw [postVal,expect] at sameType
      have kn : SurfaceA1Goal570.key i = SurfaceA1Goal570.key j := by
        have applied := congrArg readNullary sameType
        simpa [readNullary,CommonNominalFullCarrier.nominal] using applied
      have index : i = j := by simpa [SurfaceA1Goal570.key] using kn
      subst j
      exact (Stmt.enum.inj (Option.some.inj (atA.symm.trans atE))).1
    · intro same
      subst e
      have id := authored_enum_names_are_unique_in_their_physical_rows auth.2.1 atA atE
      subst j
      exact checked.mpr (postVal.trans (congrArg (fun k => CommonNominalFullCarrier.nominal k []) expect.symm))

/-- Pending capture records the original binder and written child
value; it is not an independently chosen output or a release. -/
theorem checked_pending_capture_has_the_actual_written_parent_binder
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {x : PostedLiteral} {binder actual : Nat}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : checkOutputClaim b q (x,.pendingCapture binder actual) = true) :
    ∃ p w name, WrittenDemand b f q c p x.input.child.demand w ∧
      w.expected = .outVar name ∧ binder = SurfaceA1Goal570.key x.input.child.demand.parent.implOwner + 1 ∧
      (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
        CommonNominalFullCarrier.nominal actual [] := by
  obtain ⟨p,_,_,_,written,readback⟩ :=
    accepted_original_output_claim_has_its_actual_post_write_meaning auth call accepted
  obtain ⟨actually,writtenBinder,var⟩ := readback
  obtain ⟨w,_,_,demand,_,_,_,piece⟩ := written.source.clause
  cases head : w.expected with
  | named n =>
    rw [head] at piece
    obtain ⟨_,_,shape⟩ := piece
    rw [shape] at var
    contradiction
  | outVar name =>
    refine ⟨p,w,name,demand,head,writtenBinder,?_⟩
    simp [overwriteLiteral,actually,written.literal] <;> rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
