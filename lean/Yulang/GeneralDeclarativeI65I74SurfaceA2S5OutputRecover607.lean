import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputInputs607

/-! Derive output ingredients from the actual ordinary child and the
original parent. None of the reads compare outputs. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5
open SurfaceA1Goal570 (Located key labelKey)
open PreHead.Ground

private theorem find_original_reservation_is_fresh
    {f : File} {q : Nat} {c : Call} {p : S2.Prefix}
    (ex : S2.ExactPrefix f q c p)
    {i : Nat} {kind : S2.OutputKind} {r : S2.Reservation}
    (hit : S2.readReservation p i kind = some r) : notOldInputSlot f q r.id :=
  (ex.2.2.2.2.2.2.2.2.2.1 r (List.mem_of_find?_eq_some hit)).1

private theorem actual_ground_child_has_a_named_impl_head
    {f : File} {w : Where} {a : Attempt} {leaf : Impl} {s : SurfaceA1Goal570.Span} {k : Nat}
    (loc : f.rows[a.implOwner]? = some (⟨s,.impl leaf⟩ : Located Stmt))
    (candidate : WrittenAttempt f w a) (rigid : a.expected = .rigid k) :
    ∃ n, leaf.head = .named n := by
  obtain ⟨d,atImpl,_,_,expected⟩ := candidate
  have source : atStmt f a.implOwner = some (.impl leaf) := by simp [atStmt,loc]
  have same := Stmt.impl.inj (Option.some.inj (atImpl.symm.trans source))
  subst d
  cases head : leaf.head with
  | named n => exact ⟨n,rfl⟩
  | list name => simp [head,WrittenExpected,rigid] at expected

private theorem literal_child_output_from_named_member
    {f : File} {w : Where} {a : Attempt} {leaf parent : Impl}
    {row parentRow : S3.TypedRow} {k : Nat}
    (sc : SyntaxScope f)
    (loc : f.rows[a.implOwner]? = some (⟨row.span,.impl leaf⟩ : Located Stmt))
    (parentAt : ∃ (i : Nat), f.rows[i]? = some (⟨parentRow.span,.impl parent⟩ : Located Stmt))
    (hp : parent.whereClause = some w)
    (member : WrittenAttempt f w a) (rigid : a.expected = .rigid k)
    (typed : S3.WrittenDeclaration f a.implOwner row.span leaf row.declaration)
    (sameRole : leaf.role = w.role) :
    ∃ (o : Output) (n : String) (j : Nat) (eqn : GeneralDeclarations.Equation),
      leaf.output = some o ∧ o.rhs = .named n ∧ S3.EnumAt f n j ∧
      row.declaration.associated = [eqn] ∧ eqn.rhs = .app (key j) [] ∧
      eqn.name = labelKey w.outName ∧
      S3.WrittenSite f a.implOwner row.span .implRhs eqn.id n := by
  obtain ⟨i,parentLoc⟩ := parentAt
  have pGrammar := S3.grammar_supplies_all_local_names_and_shapes sc (S3.written_impl_is_scoped sc parentLoc)
  have lGrammar := S3.grammar_supplies_all_local_names_and_shapes sc (S3.written_impl_is_scoped sc loc)
  obtain ⟨j,r,_,role,_,out,_,_,_,_,_,associated⟩ := typed
  obtain ⟨j',r',_,need,requested⟩ := pGrammar.whereRole w hp
  have roleId := two_written_positions_of_same_role_name_agree sc role.1 need.1
    (role.2.trans (sameRole.trans need.2.symm))
  subst j'
  have realRole := Stmt.role.inj (Option.some.inj (role.1.symm.trans need.1))
  subst r'
  obtain ⟨headName,head⟩ := actual_ground_child_has_a_named_impl_head loc member rigid
  cases own : leaf.output with
  | none => simp [own,requested] at out
  | some o =>
    cases rhs : o.rhs with
    | outVar v =>
      obtain ⟨other,hw,_⟩ := lGrammar.associatedBinder o v own rhs
      have notNamed := lGrammar.whereHead other hw
      rw [head] at notNamed
      contradiction
    | named n =>
      rw [S3.WrittenAssociated,own] at associated
      obtain ⟨eqn,rs,nameAt,value,site⟩ := associated
      have field : o.name = w.outName := by
        have a := out.symm.trans requested
        simpa [own] using a
      rw [rhs] at value
      obtain ⟨j,atEnum,value⟩ := value
      exact ⟨o,n,j,eqn,rfl,rhs,atEnum,rs,value,nameAt.trans (congrArg labelKey field),
        by simpa [rhs,TypePiece.spell] using site⟩

/-- The compiled selected ordinary occurrence yields exact original
literal and where sites, with real S2 reservations for both. -/
theorem unchanged_scoped_original_literal_inputs_hold : ScopedOriginalLiteralInputs607 := by
  intro b f q c child auth call read
  obtain ⟨p,ss,w,_,k,_,_,roster,exactRoster,_,_,_,_,whereD,atChild,member,rigid,_,_,chosenRow,_⟩ :=
    computed_child_receipt_certifies_its_own_written_payload auth call read
  have demand := whereD
  obtain ⟨prow,pre,_,_,_,receipt,_,_,cl,ex,_,_,req,_,outs,_⟩ := whereD
  obtain ⟨parent,parentAt,parentWhere⟩ := receipt.body
  obtain ⟨j',r',cl',ex',mark,_,req',_,_,exs,whereField,piece,orig,own,span,site,byte,tok,_,_⟩ := receipt.typed
  have clauses := (List.cons.inj (req'.symm.trans req)).1
  subst cl'
  have equations := (List.cons.inj (exs.symm.trans outs)).1
  subst ex'
  obtain ⟨locOwner,locSpan,leaf,atLeaf,_,leafRow⟩ := exactRoster.prepared.declarations.backward
    child.attempt.implOrdinal child.row atChild
  have owner := leafRow.1.symm.trans chosenRow.1
  subst locOwner
  have leafAt : f.rows[child.attempt.implOwner]? =
      some (⟨child.row.span,.impl leaf⟩ : Located Stmt) := by
    rw [leafRow.2.2.1]
    exact atLeaf
  have sameRole : leaf.role = w.role := by
    obtain ⟨d,atD,r,_,_⟩ := member
    have atThis : atStmt f child.attempt.implOwner = some (.impl leaf) := by simp [atStmt,leafAt]
    have same := Stmt.impl.inj (Option.some.inj (atD.symm.trans atThis))
    subst d
    exact r
  have leafExact : S3.WrittenRow f child.attempt.implOwner child.row.span leaf child.row :=
    leafRow.2.2.1.symm ▸ leafRow
  obtain ⟨out,n,jEnum,prod,ho,hr,enumAt,hasProd,asCtor,sameField,leafSite⟩ :=
    literal_child_output_from_named_member auth.2.1 leafAt ⟨_,parentAt⟩ parentWhere
      member rigid leafExact.2.2.2 sameRole
  have whereSite : S3.WrittenSite f child.demand.parent.implOwner prow.span .whereRhs ex.id w.expected.spell :=
    ⟨mark,orig,own,span,site,byte,tok⟩
  have preCert := exactRoster.prepared.scheme.prefixExact
  obtain ⟨wr,wHit,_,_,_,wByte,_,_,wid⟩ := S3.same_source_equation_has_one_physical_reservation
    (k := .implResult) preCert leafSite
  obtain ⟨ws,sHit,_,_,_,sByte,_,_,sid⟩ := S3.same_source_equation_has_one_physical_reservation
    (k := .whereResult) preCert whereSite
  have realChild := leafRow.1
  have wrRead : S2.readReservation p.scheme.originalPrefix child.row.source .implResult = some wr := by
    rw [realChild]
    exact wHit
  have separate : wr.id ≠ ws.id := by
    rw [wid,sid]
    simp [S2.slotId,S2.OutputKind.bit] <;> omega
  let x : LiteralInputs := ⟨child,prod,ex,wr,ws,key jEnum⟩
  refine ⟨p,ss,x,roster,exactRoster,?_,rfl,?_⟩
  · simp [readInputs,read,roster,pre.sameTypedRow,req,outs,hasProd,asCtor,wrRead,sHit,x]
  · exact ⟨⟨w,prow,cl,demand,pre.sameTypedRow,req,outs,piece⟩,
      ⟨leaf,out,n,jEnum,leafAt,leafExact,ho,hr,enumAt,hasProd,asCtor,rfl⟩,
      sameField.trans whereField.symm,wrRead,sHit,wByte,sByte,find_original_reservation_is_fresh preCert wrRead,
      find_original_reservation_is_fresh preCert sHit,separate⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
