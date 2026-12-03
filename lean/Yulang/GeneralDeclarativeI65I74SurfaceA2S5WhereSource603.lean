import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReadSeat603

/-! Source-only handoff for the chosen physical seat's written requirement.
The label below describes a typed source argument. It does not say a
solver, a child implementation, or K2 actually inspects that argument. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open SurfaceA1Goal570 (Located key labelKey)
open S1 S1.File596 S1.Frame597

private theorem read_written_body_has_its_own_declaration
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow} {d : Impl}
    (proof : ReadSeatEvidence b f q c s r) (here : atStmt f s.implOwner = some (.impl d)) :
    f.rows[s.implOwner]? = some (⟨r.span,.impl d⟩ : Located Stmt) ∧
      S3.WrittenDeclaration f s.implOwner r.span d r.declaration := by
  obtain ⟨other,loc,desc,_⟩ := proof.written
  have there : atStmt f s.implOwner = some (.impl other) := by simp [atStmt,loc]
  have same := Stmt.impl.inj (Option.some.inj (there.symm.trans here))
  subst other
  exact ⟨loc,desc⟩

theorem outputless_authored_seat_does_not_acquire_a_where_obligation
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow} {d : Impl}
    (proof : ReadSeatEvidence b f q c s r) (here : atStmt f s.implOwner = some (.impl d))
    (noneWritten : d.whereClause = none) :
    r.declaration.requirements = [] ∧ r.declaration.outputBinders = [] := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,w,_⟩⟩ := read_written_body_has_its_own_declaration proof here
  rwa [S3.WrittenWhere,noneWritten] at w

structure WrittenWhereSeatReceipt (b : ByteArray) (f : File) (q : Nat) (s : Seat)
    (r : S3.TypedRow) (w : Where) : Prop where
  body : ∃ d, f.rows[s.implOwner]? = some (⟨r.span,.impl d⟩ : Located Stmt) ∧ d.whereClause = some w
  typed : ∃ (j : Nat) (role : Role) (cl : GeneralDeclarations.Clause) (eqn : GeneralDeclarations.Equation)
    (token : Mark),
    S3.RoleAt f w.role j role ∧
    r.declaration.requirements = [cl] ∧ cl.role = key j ∧
    cl.arguments = [.var (key s.implOwner)] ∧ cl.outputs = [eqn] ∧
    eqn.name = labelKey w.outName ∧ S3.WrittenPiece f s.implOwner w.expected eqn.rhs ∧
    ExactOrigin f token ∧ token.owner = s.implOwner ∧ token.ownerSpan = r.span ∧
    token.site = .whereRhs ∧ token.span.startByte = eqn.id ∧ token.token = w.expected.spell ∧
    b.extract token.span.startByte token.span.endByte = w.expected.spell.toByteArray ∧
    ∃ (p : S4.Prepared) (head : Frame) (field tail clause : Mark),
      S4.prepareOriginal b q = some p ∧
      WhereChainAt p.origins.owners p.origins.children head token field tail clause

theorem original_eligible_seat_anchors_its_literal_where_argument_to_its_own_owner
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {s : Seat} {r : S3.TypedRow}
    {d : Impl} {w : Where}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (computed : readSeatOriginal b q s = some r)
    (here : atStmt f s.implOwner = some (.impl d)) (clause : d.whereClause = some w) :
    WrittenWhereSeatReceipt b f q s r w := by
  have payload := any_successful_original_seat_read_has_the_exact_source_payload auth call computed
  obtain ⟨loc,desc⟩ := read_written_body_has_its_own_declaration payload here
  obtain ⟨_,_,_,_,_,_,_,_,_,_,wh,_⟩ := desc
  rw [S3.WrittenWhere,clause] at wh
  obtain ⟨j,r0,c0,e0,role,_,req,code,args,_,outputs,field,expected,site,_⟩ := wh
  obtain ⟨m,origin,owner,span,kind,address,spelling⟩ := site
  obtain ⟨p,run,prep⟩ := S4.one_original_input_prepares_all_four_stages_without_selection auth call
  have certify := prep.fromSource.2
  have onTape := actual_source_origin_occurs_in_ordered_child_tape certify origin.1
  obtain ⟨head,arg,tail,cl,rooted⟩ :=
    certified_written_where_chain_is_under_one_original_owner certify onTape kind
  have exactBytes : b.extract m.span.startByte m.span.endByte = w.expected.spell.toByteArray := by
    rw [auth.1,←spelling]
    exact origin.2
  exact ⟨⟨d,loc,clause⟩,⟨j,r0,c0,e0,m,role,req,code,args,outputs,field,expected,
    origin,owner,span,kind,address,spelling,exactBytes,p,head,arg,tail,cl,run,rooted⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
