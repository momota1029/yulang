import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectTicket609

/-! I116 positive reachability for actual zero/one-row childless
release-free activities. The source comparison cannot choose a row. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S1.Frame597 S4 S5 PreHead PostOutput
open SurfaceA1Goal570 (Located Span key labelKey)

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



theorem i116_accepted_no_child_has_its_fitted_direct_ticket
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root : Entry} {after : After}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (pick : I116.sourceHeadPick f c = some ⟨root,none⟩)
    (chosen : I116.SourceAccepts f c ⟨root,none⟩ after) :
    ∃ t p, checkChildlessTicket b q t = true ∧ t.root = root ∧ t.after = after ∧
      rosterOriginal b q = some (p,[t.post.root.seat]) ∧ ExactChildlessTicket b f q c p t := by
  obtain ⟨p,got,h,roster,ingress,owner,ordinal,rootAt⟩ :=
    i116_original_no_child_selection_reaches_the_actual_guarded_declaration auth call pick
  obtain ⟨p',out,roster',ran,rootRead,fit⟩ := unchanged_original_direct_output_holds b f q c got auth call h
  have same := (Prod.mk.inj (Option.some.inj (roster.symm.trans roster'))).1
  subst p'
  have owner' : out.root.seat.implOwner = root.source := by rw [rootRead,owner]
  have rank' : out.root.seat.ordinal = root.ordinal := by rw [rootRead,ordinal]
  obtain ⟨d,loc,noWhere,effect⟩ := fit.exactEffect
  rw [owner'] at loc
  obtain ⟨span,syntaxEq⟩ := Located.mk.inj (Option.some.inj (loc.symm.trans rootAt))
  have same := Stmt.impl.inj syntaxEq
  subst d
  have accepted : afterPick ⟨root,none⟩ = .accepted ⟨root,none⟩ after := by
    simpa [I116.SourceAccepts,I116.sourceOutcome,pick] using chosen
  have checked : childlessEffectLink f out root after := by
    cases action : out.action with
    | noOutput =>
      rw [action,ExactDirectAction] at effect
      simp [afterPick,noWhere,rootDirect,effect.1] at accepted
      subst after
      exact ⟨owner'.symm,rank'.symm,noWhere,rfl,rfl,by simp [action]⟩
    | literal e r address val =>
      rw [action,ExactDirectAction] at effect
      obtain ⟨o,n,i,output,rhs,enum,_,field,_,_,reserve,_,rOrdinal,_,_,_,_,_,_,observed⟩ := effect
      simp [afterPick,noWhere,rootDirect,output,writtenClosed,rhs] at accepted
      subst after
      rw [owner'] at reserve
      have prefixExact := ingress.pre.exactRoster.prepared.scheme.prefixExact
      obtain ⟨spanOfR,source,_⟩ := impl_reservation_uses_the_entire_authored_rhs_span prefixExact reserve rootAt output
      have ens : enumCtor f n = some val := by rw [observed]; exact enum_ctor_of_original_name auth.2.1 enum
      have rank : r.implOrdinal = root.ordinal := rOrdinal.trans rank'
      exact ⟨owner'.symm,rank'.symm,noWhere,rfl,rfl,by
        rw [action]
        exact ⟨source.symm,rank.symm,spanOfR.symm,field.symm,ens,rfl⟩⟩
  let t : ChildlessTicket := ⟨out,root,after,p.scheme.originalPrefix.eqAddresses,p.scheme.originalPrefix.preSteps⟩
  have plain : atStmt f q = some (.call c) := call
  have actualChoice : I116.sourceOutcome f c = .accepted ⟨root,none⟩ after := chosen
  have read : readChildlessTicket b q = some t := by
    simp [readChildlessTicket,ran,roster,ingress.pre.exactRoster.prepared.fromSource.1,plain,actualChoice,checked,t]
  have h := ingress.pre.exactRoster.prepared.scheme.prefixExact
  refine ⟨t,p,checking_childless_ticket_recomputes_original_effect.mpr read,rfl,rfl,
    rootRead.symm ▸ roster,⟨fit,chosen,checked,?_,h.2.2.2.2.2.2.2.1⟩⟩
  change p.scheme.originalPrefix.eqAddresses = _
  rw [h.2.2.2.2.2.1,h.2.2.1]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
