import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ParentReference608
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReleaseWire608

/-! Both written output spans and the distinguishing original where
site are source-derived, independently of the decoded value. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5
open PreHead
open SurfaceA1Goal570 (Span Located key labelKey)

private theorem lookup_mem_and_key
    {f : File} {q : Nat} {c : Call} {p : S2.Prefix} {owner : Nat} {k : S2.OutputKind}
    {r : S2.Reservation} (ex : S2.ExactPrefix f q c p)
    (read : S2.readReservation p owner k = some r) :
    r ∈ S2.sourceReservations f ∧ r.source = owner ∧ r.kind = k := by
  have mem := List.mem_of_find?_eq_some read
  rw [ex.2.2.2.2.2.2.2.2.1] at mem
  have keys := List.find?_some read
  exact ⟨mem,of_decide_eq_true keys⟩

private theorem impl_reservation_uses_the_entire_authored_rhs_span
    {f : File} {q i : Nat} {c : Call} {p : S2.Prefix}
    {s : Span} {d : Impl} {o : Output} {r : S2.Reservation}
    (ex : S2.ExactPrefix f q c p)
    (hit : S2.readReservation p i .implResult = some r)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (own : d.output = some o) :
    r.mark.span = outputRhsSpan d s o ∧ r.source = i ∧
      r.implOrdinal = I116.priorImplCount f i := by
  obtain ⟨mem,owner,kind⟩ := lookup_mem_and_key ex hit
  obtain ⟨origin,mowner,site,_,_,ord⟩ := S2.reference_reservation_has_real_origin_and_exact_number mem
  let part := (partsOfOutput d o)[1]'(by simp [partsOfOutput])
  let written := markOf i (⟨s,.impl d⟩ : Located Stmt) part
  have partAt : part ∈ parts (.impl d) := by simp [part,parts,own,partsOfOutput]
  have old : SourceOrigin f written := ⟨_,part,loc,partAt,rfl⟩
  have same := origins_unique_at_owner_and_site origin old (mowner.symm.trans owner)
    (site.trans (by rw [kind]; rfl))
  exact ⟨by rw [same]; simp [written,part,markOf,partsOfOutput,outputRhsSpan,String.append_assoc],owner,ord.trans (congrArg (I116.priorImplCount f) owner)⟩

private theorem where_reservation_uses_the_entire_authored_rhs_span
    {f : File} {q i : Nat} {c : Call} {p : S2.Prefix}
    {s : Span} {d : Impl} {w : Where} {r : S2.Reservation}
    (ex : S2.ExactPrefix f q c p)
    (hit : S2.readReservation p i .whereResult = some r)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (own : d.whereClause = some w) :
    r.mark.span = whereOutputSpan d s w := by
  obtain ⟨mem,owner,kind⟩ := lookup_mem_and_key ex hit
  obtain ⟨origin,mowner,site,_,_,_⟩ := S2.reference_reservation_has_real_origin_and_exact_number mem
  let part := (partsOfWhere d w)[3]'(by simp [partsOfWhere])
  let written := markOf i (⟨s,.impl d⟩ : Located Stmt) part
  have partAt : part ∈ parts (.impl d) := by simp [part,parts,own,partsOfWhere]
  have old : SourceOrigin f written := ⟨_,part,loc,partAt,rfl⟩
  have same := origins_unique_at_owner_and_site origin old (mowner.symm.trans owner)
    (site.trans (by rw [kind]; rfl))
  rw [same]
  simp [written,part,markOf,partsOfWhere,whereOutputSpan,whereCallee,argLead,String.append_assoc]


private theorem enum_ctor_of_original_name {f : File} {n : String} {i : Nat}
    (sc : SyntaxScope f) (atEnum : S3.EnumAt f n i) : enumCtor f n = some (key i) := by
  obtain ⟨tag,hit⟩ := atEnum
  have known : n ∈ enumNames f := by
    unfold enumNames
    obtain ⟨row,atRow,tag⟩ := Option.map_eq_some_iff.mp hit
    exact List.mem_filterMap.mpr ⟨row,List.mem_of_getElem? atRow,by rw [tag]⟩
  obtain ⟨j,read,other⟩ := S3.enumAtName_exists_of_written_name known
  obtain ⟨t,exact⟩ := other
  have id := authored_enum_names_are_unique_in_their_physical_rows sc hit exact
  subst j
  simp [enumCtor,read]


private def twoWriteReferenceAfter (r l : Entry) (w : Where) (o co : Output)
    (a b : String) : After :=
  let x := authoredWrite l co a
  let y := authoredWrite r o b
  let cl := spanAt r.span (implLead r.declaration) (whereText w)
  let e := whereOutputSpan r.declaration r.span w
  let done : CompletedWhere := ⟨r.source,l.source,cl,e,w.outName,w.expected,a⟩
  let grant : Release := ⟨r.source,l.source,o.name,y.rhsSite,b⟩
  ⟨[x,y],some done,some grant,
    [pickStamp r,pickStamp l,.write x,.settled done,.write y,.release grant]⟩

private theorem source_positive_decomposes_to_exact_two_write_sequence
    {r l : Entry} {a : After} (h : afterPick ⟨r,some l⟩ = .accepted ⟨r,some l⟩ a) :
    ∃ w o co old new, r.declaration.whereClause = some w ∧ r.declaration.output = some o ∧
      l.declaration.output = some co ∧ co.rhs = .named old ∧ outputAfterWhere o w old = some new ∧
      a = twoWriteReferenceAfter r l w o co old new := by
  cases hw : r.declaration.whereClause with
  | none => simp [afterPick,hw] at h
  | some w =>
    cases ho : r.declaration.output with
    | none => simp [afterPick,hw,ho] at h
    | some o =>
      cases hc : l.declaration.output with
      | none => simp [afterPick,hw,ho,hc] at h
      | some co =>
        cases old : co.rhs with
        | outVar n => simp [afterPick,hw,ho,hc,writtenClosed,old] at h
        | named oldName =>
          cases e : w.expected with
          | outVar v =>
            cases out : outputAfterWhere o w oldName with
            | none => simp [afterPick,hw,ho,hc,writtenClosed,old,afterOneChild,e,afterOneChild.finishChild,out] at h
            | some n =>
              simp [afterPick,hw,ho,hc,writtenClosed,old,afterOneChild,e,
                afterOneChild.finishChild,out] at h
              exact ⟨w,o,co,oldName,n,rfl,rfl,rfl,old,out,by simpa [twoWriteReferenceAfter,e] using h.symm⟩
          | named wanted =>
            by_cases agree : wanted = oldName
            · cases out : outputAfterWhere o w oldName with
              | none => simp [afterPick,hw,ho,hc,writtenClosed,old,afterOneChild,e,agree,
                  afterOneChild.finishChild,out] at h
              | some n =>
                simp [afterPick,hw,ho,hc,writtenClosed,old,afterOneChild,e,agree,
                  afterOneChild.finishChild,out] at h
                exact ⟨w,o,co,oldName,n,rfl,rfl,rfl,old,out,by simpa [twoWriteReferenceAfter,e,agree] using h.symm⟩
            · simp [afterPick,hw,ho,hc,writtenClosed,old,afterOneChild,e,agree] at h

private theorem two_written_sites_in_one_original_owner_share_their_start
    {f : File} {i : Nat} {s : Span} {site : Site} {a b : Nat} {token : String}
    (x : S3.WrittenSite f i s site a token) (y : S3.WrittenSite f i s site b token) :
    a = b := by
  obtain ⟨m,orig,own,_,tag,pos,_⟩ := x
  obtain ⟨n,orig',own',_,tag',pos',_⟩ := y
  have same := origins_unique_at_owner_and_site orig.1 orig'.1 (own.trans own'.symm) (tag.trans tag'.symm)
  exact pos.symm.trans ((congrArg (fun x : Mark => x.span.startByte) same).trans pos')

/-- Independent I116 accepted ground calls do not lose their original
release to the new settlement, address, or fitted-output checks. -/
theorem all_i116_accepted_two_write_calls_reach_the_exact_release_ticket
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root leaf : Entry} {after : After}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,some leaf⟩)
    (positive : I116.SourceAccepts f c ⟨root,some leaf⟩ after) :
    ∃ t, checkReleaseTicket b q t = true ∧ t.pick = ⟨root,some leaf⟩ ∧ t.after = after ∧
      ∃ p ss, rosterOriginal b q = some (p,ss) ∧ ExactReleaseTicket b f q c p t := by
  obtain ⟨p,ss,post,roster,ex,ran,fitted,rootOwner,rootOrd,leafOwner,leafOrd⟩ :=
    all_i116_accepted_single_child_picks_reach_both_fitted_writes auth call pick positive
  have pass : afterPick ⟨root,some leaf⟩ = .accepted ⟨root,some leaf⟩ after := by
    simpa [I116.SourceAccepts,I116.sourceOutcome,pick] using positive
  obtain ⟨w,po,lo,oldName,newName,whereAt,parentOut,leafOut,literal,rhsEval,trace⟩ :=
    source_positive_decomposes_to_exact_two_write_sequence pass
  have original := fitted.original
  have old := original.settled.written
  have prefixExact := ex.prepared.scheme.prefixExact
  obtain ⟨rootAt,leafAt,leafRank⟩ := i116_ground_selection_reads_exact_parent_and_child_spans pick
  have oldRead := old.source.writerRead
  obtain ⟨ld,loo,value,i,oldLoc,leafTyped,leafOut',childLiteral,oldEnum,oldEquation,_,oldCtor⟩ :=
    old.source.literal
  have childRow := leafTyped.1
  rw [childRow,leafOwner] at oldRead
  obtain ⟨childSpan,childSource,childOrdinal⟩ := impl_reservation_uses_the_entire_authored_rhs_span
    prefixExact oldRead leafAt leafOut
  rw [leafOwner] at oldLoc
  obtain ⟨spanL,declL⟩ := SurfaceA1Goal570.Located.mk.inj (Option.some.inj (oldLoc.symm.trans leafAt))
  have declL' := Stmt.impl.inj declL
  subst ld
  have namedOut := Option.some.inj (leafOut'.symm.trans leafOut)
  subst loo
  have val := TypePiece.named.inj (childLiteral.symm.trans literal)
  subst value
  have getOld : enumCtor f oldName = some post.childAfter := by
    rw [fitted.sameChild,old.literal,oldCtor]
    exact enum_ctor_of_original_name auth.2.1 oldEnum
  have writerKey : post.plan.child.writerOwner = leaf.source := old.sameWriter.1.trans childSource
  have writerOrd : post.plan.child.writerOrdinal = leaf.ordinal := by
    rw [old.sameWriter.2,childOrdinal]
    exact leafRank.symm
  obtain ⟨w',pd,row,oo,rowAt,parentLoc,whereAt',out',pEq,site,meaning⟩ := original.written
  rw [rootOwner] at parentLoc
  obtain ⟨spanP,declP⟩ := SurfaceA1Goal570.Located.mk.inj (Option.some.inj (parentLoc.symm.trans rootAt))
  have declP' := Stmt.impl.inj declP
  subst pd
  have equalsReq := Option.some.inj (whereAt'.symm.trans whereAt)
  subst w'
  have equalsOut := Option.some.inj (out'.symm.trans parentOut)
  subst oo
  have parentRead := original.reservation
  rw [rootOwner] at parentRead
  obtain ⟨parentSpan,parentSource,parentOrdinal⟩ := impl_reservation_uses_the_entire_authored_rhs_span
    prefixExact parentRead rootAt parentOut
  obtain ⟨rid,_,rootSeat,_⟩ := independent_i116_pick_supplies_its_direct_written_root_seat pick
  obtain ⟨_,_,_,_,_,_,_,_,_,rank⟩ := rootSeat
  have sameOrd : post.plan.source.implOrdinal = root.ordinal := parentOrdinal.trans rank.symm
  have realWhere := old.source.whereRead
  rw [rootOwner] at realWhere
  have whereSpan := where_reservation_uses_the_entire_authored_rhs_span prefixExact realWhere rootAt whereAt
  obtain ⟨where',row2,cl,demand,row2At,reqs,byte,outIds,_,_,value⟩ := original.settled.clause
  obtain ⟨row3,pre,_,_,_,reqSource,_⟩ := demand
  have sameRow := Option.some.inj (pre.sameTypedRow.symm.trans rowAt)
  subst row3
  have sameRow' := Option.some.inj (row2At.symm.trans rowAt)
  subst row2
  obtain ⟨other,whereLoc,ofWhere⟩ := reqSource.body
  rw [rootOwner] at whereLoc
  have same := Stmt.impl.inj (SurfaceA1Goal570.Located.mk.inj (Option.some.inj (whereLoc.symm.trans rootAt))).2
  subst other
  have same := Option.some.inj (ofWhere.symm.trans whereAt)
  subst where'
  obtain ⟨d,typedLoc,typed,_⟩ := pre.root.payload.written
  rw [rootOwner] at typedLoc
  have same := Stmt.impl.inj (SurfaceA1Goal570.Located.mk.inj (Option.some.inj (typedLoc.symm.trans rootAt))).2
  subst d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,typedWhere,typedOut⟩ := typed
  rw [S3.WrittenWhere,whereAt] at typedWhere
  obtain ⟨_,_,cl',writtenEq,_,_,reqs',_,_,clauseSite,eqs,field,_,_,_⟩ := typedWhere
  have eq := (List.cons.inj (reqs.symm.trans reqs')).1
  subst cl'
  have eq := (List.cons.inj (outIds.symm.trans eqs)).1
  subst writtenEq
  have canonicalSite := S3.where_clause_id_is_exact_original_token_start auth.2.1 rootAt whereAt
  rw [rootOwner,spanP] at clauseSite
  have realByte := (two_written_sites_in_one_original_owner_share_their_start clauseSite canonicalSite).symm.trans byte
  rw [S3.WrittenAssociated,parentOut] at typedOut
  obtain ⟨oEq,assoc,fieldP,_,_⟩ := typedOut
  have eq := (List.cons.inj (pEq.symm.trans assoc)).1
  subst oEq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,typedChild⟩ := leafTyped.2.2.2
  rw [S3.WrittenAssociated,leafOut] at typedChild
  obtain ⟨lEq,assocL,fieldL,_,_⟩ := typedChild
  have eq := (List.cons.inj (oldEquation.symm.trans assocL)).1
  subst lEq
  have getNew : enumCtor f newName = some post.parentAfter := by
    rw [fitted.actualParent]
    cases shape : po.rhs with
    | named n =>
      have name : n = newName := by simpa [outputAfterWhere,shape] using rhsEval
      subst n
      rw [shape,WrittenParentValue] at meaning
      obtain ⟨j,enumName,ctor,_⟩ := meaning
      rw [ctor]
      exact enum_ctor_of_original_name auth.2.1 enumName
    | outVar n =>
      rw [shape,WrittenParentValue] at meaning
      obtain ⟨wVar,_,bind⟩ := meaning
      have same : oldName = newName := by simpa [outputAfterWhere,shape,wVar] using rhsEval
      rw [bind,ExactWhereValue] at value
      have postValue := value.2.2.1
      have eq : post.plan.child.input.ctor = post.plan.ctor := by
        simp [overwriteLiteral,CommonNominalFullCarrier.nominal] at postValue
        injection postValue
      rw [←same,←eq,oldCtor]
      exact enum_ctor_of_original_name auth.2.1 oldEnum
  have matchLink : releaseLink f post ⟨root,some leaf⟩ after := by
    rw [trace]
    exact ⟨rootOwner.symm,rootOrd.symm,writerKey.symm,writerOrd.symm,
      writerKey.symm,writerOrd.symm,childSpan.symm,parentSource.symm,sameOrd.symm,
      parentSpan.symm,fieldL.symm,fieldP.symm,getOld,getNew,rfl,rfl,rfl,realByte,
      whereSpan.symm,field.symm,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let t : ReleaseTicket := ⟨post,⟨root,some leaf⟩,after,p.scheme.originalPrefix.eqAddresses,
    p.scheme.originalPrefix.preSteps⟩
  have plainCall : atStmt f q = some (.call c) := call
  have exactChoice : I116.sourceOutcome f c = .accepted ⟨root,some leaf⟩ after := positive
  have actual : readReleaseTicket b q = some t := by
    simp [readReleaseTicket,ran,roster,ex.prepared.fromSource.1,plainCall,exactChoice,matchLink,t]
  exact ⟨t,release_ticket_recomputes_from_the_original_file.mpr actual,rfl,rfl,
    p,ss,roster,⟨fitted,positive,matchLink,by change p.scheme.originalPrefix.eqAddresses = _; rw [prefixExact.2.2.2.2.2.1,prefixExact.2.2.1],
      prefixExact.2.2.2.2.2.2.2.1⟩⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
