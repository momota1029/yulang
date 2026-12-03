import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseTicket608
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootPreservation606

/-! General positive reachability for the actual two-write ground
branch, separate from final wire/release matching. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open PreHead
open SurfaceA1Goal570 (key)
open CommonNominalFullCarrier (nominal)

private theorem picked_child_is_a_real_original_entry
    {f : File} {c : Call} {root leaf : Entry}
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩) :
    leaf ∈ I116.authoredEntries f := by
  unfold I116.sourceHeadPick at pick
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at pick
  | cons h tail =>
    cases tail with
    | cons k more => simp [roles] at pick
    | nil =>
      obtain ⟨j,r⟩ := h
      cases found : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) with
      | nil => simp [roles,found] at pick
      | cons e rest =>
        cases rest with
        | cons next more => simp [roles,found] at pick
        | nil =>
          cases cl : e.declaration.whereClause with
          | none => simp [roles,found,cl] at pick
          | some w =>
            cases op : c.operand with
            | recCall n a => simp [roles,found,cl,op] at pick
            | variant n tag =>
              cases rows : ordinaryChildFilter f w n with
              | nil => simp only [ordinaryChildFilter] at rows; simp [roles,found,cl,op,rows] at pick
              | cons l ls =>
                cases ls with
                | cons alt more => simp only [ordinaryChildFilter] at rows; simp [roles,found,cl,op,rows] at pick
                | nil =>
                  simp only [ordinaryChildFilter] at rows
                  simp [roles,found,cl,op,rows] at pick
                  obtain ⟨_,eq⟩ := pick
                  subst leaf
                  exact (List.mem_filter.mp (show l ∈ ordinaryChildFilter f w n by simp [ordinaryChildFilter,rows])).1

private theorem chosen_child_is_its_written_statement
    {f : File} {c : Call} {root leaf : Entry}
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩) :
    atStmt f leaf.source = some (.impl leaf.declaration) := by
  obtain ⟨j,_,atLeaf⟩ := List.mem_filterMap.mp (picked_child_is_a_real_original_entry pick)
  obtain ⟨loc,src,_⟩ := S3.exact_impl_entry_has_written_source atLeaf
  simp [atStmt,src,loc]

private theorem successful_original_post_write_has_its_computed_child
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {x : PostedLiteral} {r : OutputReadback}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (read : readAfterWrite b q = some (x,r)) :
    PreHead.Ground.readSoleOrdinaryChild b q = some x.input.child := by
  cases reached : PreHead.Ground.readSoleOrdinaryChild b q with
  | none =>
    have noInputs : readInputs b q = none := by simp [readInputs,reached]
    have noWrite : writeAndRead b q = none := by simp [writeAndRead,noInputs]
    simp [readAfterWrite,noWrite] at read
  | some child =>
    obtain ⟨_,_,posted,result,_,_,ran,same,_,_⟩ :=
      original_call_compares_only_its_actual_post_write_value auth call reached
    have samePost := (Prod.mk.inj (Option.some.inj (ran.symm.trans read))).1
    subst posted
    rw [same]


private theorem reference_root_is_the_actual_written_parent
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared}
    {root leaf : Entry} {x : PostedLiteral} {w : Where}
    (source : I116.sourceHeadPick f c = some ⟨root,some leaf⟩)
    (written : WrittenDemand b f q c p x.input.child.demand w) :
    x.input.child.demand.parent.implOwner = root.source ∧
    x.input.child.demand.parent.ordinal = root.ordinal ∧
    root.declaration.whereClause = some w ∧
    atStmt f x.input.child.demand.parent.implOwner = some (.impl root.declaration) := by
  obtain ⟨i,atRoot,rootSeat,_⟩ := independent_i116_pick_supplies_its_direct_written_root_seat source
  obtain ⟨row,pre,_,_,_,receipt,_⟩ := written
  have mem := (pre.exactRoster.membership _).mpr rootSeat
  have same : (⟨i,root.source,root.ordinal⟩ : Seat) = x.input.child.demand.parent := by simpa using mem
  have owner : root.source = x.input.child.demand.parent.implOwner := congrArg Seat.implOwner same
  have ord : root.ordinal = x.input.child.demand.parent.ordinal := congrArg Seat.ordinal same
  obtain ⟨d,loc,clause⟩ := receipt.body
  change atStmt f root.source = some (.impl root.declaration) at atRoot
  rw [owner] at atRoot
  have atParent : atStmt f x.input.child.demand.parent.implOwner = some (.impl d) := by simp [atStmt,loc]
  have sameImpl := Stmt.impl.inj (Option.some.inj (atParent.symm.trans atRoot))
  subst d
  exact ⟨owner.symm,ord.symm,clause,atRoot⟩

theorem independent_original_agreement_reaches_its_own_where_and_parent_post_write
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root leaf : Entry}
    {req : Where} {childOut parentOut : Output} {name : String}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩)
    (clause : root.declaration.whereClause = some req)
    (fromChild : leaf.declaration.output = some childOut) (literal : childOut.rhs = .named name)
    (fromParent : root.declaration.output = some parentOut)
    (satisfied : req.expected = .named name ∨ ∃ n, req.expected = .outVar n) :
    ∃ p ss out, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readParentAfterWrite b q = some out ∧ ExactParentPost b f q c p out ∧
      out.plan.child.input.child.demand.parent.implOwner = root.source ∧
      out.plan.child.input.child.demand.parent.ordinal = root.ordinal ∧
      out.plan.child.input.child.attempt.implOwner = leaf.source ∧
      out.plan.child.input.child.attempt.implOrdinal = leaf.ordinal := by
  obtain ⟨p,ss,x,r,roster,ex,got,written,meaning⟩ :=
    independent_ground_child_pick_reaches_original_fitted_post_write auth call pick
  have check := output_claim_checker_recomputes_the_exact_file_result.mpr got
  obtain ⟨leafOwner,leafOrdinal⟩ := verified_post_write_uses_the_independent_original_child_ordinal auth call pick check
  obtain ⟨w,_,_,demand,_,_,_,piece⟩ := written.source.clause
  obtain ⟨rootOwner,rootOrdinal,sameClause,atParent⟩ := reference_root_is_the_actual_written_parent pick demand
  have eq := Option.some.inj (clause.symm.trans sameClause)
  subst w
  obtain ⟨d,o,n,i,source,_,out,literalOut,enumAt,_,_,ctor⟩ := written.source.literal
  have actualChild : atStmt f x.input.child.attempt.implOwner = some (.impl d) := by simp [atStmt,source]
  rw [leafOwner] at actualChild
  have eq := Stmt.impl.inj (Option.some.inj (actualChild.symm.trans (chosen_child_is_its_written_statement pick)))
  subst d
  have eq := Option.some.inj (out.symm.trans fromChild)
  subst o
  have eq := TypePiece.named.inj (literalOut.symm.trans literal)
  subst n
  have value : ∃ v, settleReadback r = some v := by
    rcases satisfied with same | ⟨var,same⟩
    · rw [same] at piece
      obtain ⟨j,enumAt',tag⟩ := piece
      obtain ⟨t,atI⟩ := enumAt
      obtain ⟨t',atJ⟩ := enumAt'
      have ij := authored_enum_names_are_unique_in_their_physical_rows auth.2.1 atI atJ
      subst j
      cases r with
      | pendingCapture k a =>
        have h := meaning.2.2
        rw [tag] at h
        contradiction
      | closed a expected flag =>
        obtain ⟨_,which,agrees⟩ := meaning
        have exp := GeneralDeclarationPatterns.Pattern.app.inj (which.symm.trans tag) |>.1
        have model : (overwriteLiteral p.leastModel x.outputSlot x.input.ctor x.outputSlot).1 =
            nominal expected [] := by
          rw [exp,←ctor]
          simp [overwriteLiteral] <;> rfl
        have yes := agrees.mpr model
        exact ⟨.equalClosed expected,by simp [settleReadback,yes]⟩
    · rw [same] at piece
      have varShape : x.input.expected.rhs = .var (key x.input.child.demand.parent.implOwner+1) := piece
      cases r with
      | pendingCapture k a => exact ⟨.capture k a,rfl⟩
      | closed a e flag =>
        have h := meaning.2.1
        rw [varShape] at h
        contradiction
  obtain ⟨v,yes⟩ := value
  have read : readSettlement b q = some (x,v) := by simp [readSettlement,got,yes]
  have settled := exact_child_post_write_discharges_only_its_written_where written meaning yes
  have child := successful_original_post_write_has_its_computed_child auth call got
  obtain ⟨plan,run,px,_,exactPlan⟩ := the_actual_parent_rhs_uses_its_own_settled_clause_and_original_reservation
    auth call roster ex read settled child atParent fromParent
  obtain ⟨posted,post,byPlan,exactPost⟩ := actual_original_parent_write_has_a_fitted_two_row_readback
    roster ex run exactPlan
  exact ⟨p,ss,posted,roster,ex,post,exactPost,by rw [byPlan,px,rootOwner],
    by rw [byPlan,px,rootOrdinal],by rw [byPlan,px,leafOwner],by rw [byPlan,px,leafOrdinal]⟩

/-- Every I116 source-accepted pick in the one-child arm reaches the
later actual parent write. This does not yet claim checker completeness
for the full I116 wire/Packet or for non-ground/no-child arms. -/
theorem all_i116_accepted_single_child_picks_reach_both_fitted_writes
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root leaf : Entry} {after : After}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩)
    (positive : I116.SourceAccepts f c ⟨root,some leaf⟩ after) :
    ∃ p ss out, rosterOriginal b q = some (p,ss) ∧ ExactOriginalRoster b f q c p ss ∧
      readParentAfterWrite b q = some out ∧ ExactParentPost b f q c p out ∧
      out.plan.child.input.child.demand.parent.implOwner = root.source ∧
      out.plan.child.input.child.demand.parent.ordinal = root.ordinal ∧
      out.plan.child.input.child.attempt.implOwner = leaf.source ∧
      out.plan.child.input.child.attempt.implOrdinal = leaf.ordinal := by
  have pass : afterPick ⟨root,some leaf⟩ = .accepted ⟨root,some leaf⟩ after := by
    simpa [I116.SourceAccepts,I116.sourceOutcome,pick] using positive
  cases req : root.declaration.whereClause with
  | none => simp [afterPick,req] at pass
  | some w =>
    cases own : root.declaration.output with
    | none => simp [afterPick,req,own] at pass
    | some o =>
      cases fromLeaf : leaf.declaration.output with
      | none => simp [afterPick,req,own,fromLeaf] at pass
      | some childOut =>
        cases literal : childOut.rhs with
        | outVar n => simp [afterPick,req,own,fromLeaf,writtenClosed,literal] at pass
        | named name =>
          apply independent_original_agreement_reaches_its_own_where_and_parent_post_write
            auth call pick req fromLeaf literal own
          cases e : w.expected with
          | outVar n => exact Or.inr ⟨n,rfl⟩
          | named text =>
            by_cases eq : text = name
            · exact Or.inl (by simp [eq])
            · simp [afterPick,req,own,fromLeaf,writtenClosed,literal,afterOneChild,e,eq] at pass


/-- Both filtered positions come from the file itself, with full byte
spans and not just their names or ordinals. -/
theorem i116_ground_selection_reads_exact_parent_and_child_spans
    {f : File} {c : Call} {root leaf : Entry}
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩) :
    f.rows[root.source]? = some (⟨root.span,.impl root.declaration⟩ : SurfaceA1Goal570.Located Stmt) ∧
    f.rows[leaf.source]? = some (⟨leaf.span,.impl leaf.declaration⟩ : SurfaceA1Goal570.Located Stmt) ∧
    leaf.ordinal = I116.priorImplCount f leaf.source := by
  have entry_exact {a : Entry} (mem : a ∈ I116.authoredEntries f) :
      f.rows[a.source]? = some (⟨a.span,.impl a.declaration⟩ : SurfaceA1Goal570.Located Stmt) ∧
      a.ordinal = I116.priorImplCount f a.source := by
    obtain ⟨k,_,read⟩ := List.mem_filterMap.mp mem
    obtain ⟨loc,owner,rank⟩ := S3.exact_impl_entry_has_written_source read
    rw [owner]
    exact ⟨loc,rank⟩
  refine ⟨(entry_exact ?_).1,entry_exact (picked_child_is_a_real_original_entry pick)⟩
  unfold I116.sourceHeadPick at pick
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at pick
  | cons h tail =>
    cases tail with
    | cons k more => simp [roles] at pick
    | nil =>
      obtain ⟨j,r⟩ := h
      cases roots : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) with
      | nil => simp [roles,roots] at pick
      | cons entry rest =>
        cases rest with
        | cons next more => simp [roles,roots] at pick
        | nil =>
          have mem : entry ∈ I116.authoredEntries f :=
            (List.mem_filter.mp (show entry ∈ (I116.authoredEntries f).filter
              (I116.appliesToReceiver r.name c.method) by simp [roots])).1
          cases req : entry.declaration.whereClause with
          | none => simp [roles,roots,req] at pick
          | some w =>
            cases op : c.operand with
            | recCall n a => simp [roles,roots,req,op] at pick
            | variant n tag =>
              cases child : (I116.authoredEntries f).filter (fun e =>
                  e.declaration.role == w.role && e.declaration.head == .named n) with
              | nil => simp [roles,roots,req,op,child] at pick
              | cons e es =>
                cases es with
                | cons alt more => simp [roles,roots,req,op,child] at pick
                | nil =>
                  simp [roles,roots,req,op,child] at pick
                  obtain ⟨eq,_⟩ := pick
                  subst root
                  exact mem

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
