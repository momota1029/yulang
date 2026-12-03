import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Exact600
import Yulang.GeneralDeclarativeI65I74SurfaceA2S2ReservationProvenance599

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located key)
open S1 S1.File596 S1.Frame597
open GeneralDeclarations (Clause Equation OutputBinder)

theorem same_source_equation_has_one_physical_reservation {f : File} {q : Nat} {c : Call}
    {p : S2.Prefix} {i : Nat} {s : Span} {k : S2.OutputKind} {id : Nat}
    {token : String} (exactPrefix : S2.ExactPrefix f q c p)
    (written : WrittenSite f i s k.site id token) :
    ∃ r, S2.readReservation p i k = some r ∧
      r.source = i ∧ r.kind = k ∧ r.mark.ownerSpan = s ∧
      r.mark.span.startByte = id ∧ r.mark.token = token ∧
      r.raw = rawSpanFor r.mark ∧ r.id = S2.slotId f.rows.length i k := by
  obtain ⟨m,origin,owner,span,site,start,spell⟩ := written
  let r : S2.Reservation := ⟨m.owner,I116.priorImplCount f m.owner,k,
    S2.slotId f.rows.length m.owner k,m,rawSpanFor m⟩
  obtain ⟨_,take,_⟩ :=
    S2.every_written_output_rhs_has_one_exact_source_reservation exactPrefix origin.1 site
  have take' : S2.readReservation p i k = some r := by
    rw [←owner]
    exact take
  exact ⟨r,take',owner,rfl,span,start,spell,rfl,congrArg (fun x => S2.slotId f.rows.length x k) owner⟩


theorem typed_where_equation_and_S2_reservation_share_the_written_token
    {b : ByteArray} {f : File} {q i : Nat} {c : Call} {s : Span}
    {d : Impl} {w : Where} {rows : List TypedRow} {p : S2.Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (raw : S2.checkPrefix b q p = true) (typed : checkOriginal b rows = true)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (hw : d.whereClause = some w) :
    ∃ row clause eqn res t head arg tail originClause,
      rows[I116.priorImplCount f i]? = some row ∧
      row.declaration.requirements = [clause] ∧ clause.outputs = [eqn] ∧
      S2.readReservation p i .whereResult = some res ∧
      res.mark.span.startByte = eqn.id ∧ res.raw.startByte = eqn.id - 1 ∧
      originClause.span.startByte = clause.id ∧
      row.declaration.outputBinders = (match w.expected with
        | .named _ => []
        | .outVar _ => [⟨key i+1,clause.id,eqn.id⟩]) ∧
      recoverLexicalTransfer b = some t ∧ t.owners[i]? = some head ∧
      WhereChainAt t.owners t.children head res.mark arg tail originClause := by
  have built : lowerOriginal b = some rows := by
    simpa only [checkOriginal,beq_iff_eq] using typed
  have ex := (lower_original_iff_exact_typed_table auth).mp built
  obtain ⟨row,position,source⟩ := ex.forward i s d loc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,wh,_⟩ := source.2.2.2
  rw [WrittenWhere,hw] at wh
  obtain ⟨_,_,cl,eqn,_,_,req,_,_,clSite,outs,_,_,site,binders⟩ := wh
  have rawExact := (S2.original_check_iff_independent_exact_prefix auth call).mp raw
  obtain ⟨res,hit,resSource,kind,_,id,_,span,_⟩ :=
    same_source_equation_has_one_physical_reservation (k := .whereResult) rawExact site
  obtain ⟨t,head,arg,tail,clause,got,on,chain⟩ :=
    S2.accepted_where_reservation_retains_all_original_ancestry_under_its_own_statement raw hit
  have mem := List.mem_of_find?_eq_some hit
  rw [rawExact.2.2.2.2.2.2.2.2.1] at mem
  have rr := S2.reference_reservation_has_real_origin_and_exact_number mem
  have whereAt : res.mark.site = .whereRhs := by
    simpa [kind,S2.OutputKind.site] using rr.2.2.1
  have ownerRes : res.mark.owner = i := rr.2.1.symm.trans resSource
  have lexical := recoverLexicalTransfer_iff_original_reference.mp got
  have sameFile : t.file = f := Option.some.inj
    (((original_file_decoder_iff_actual_written_file _ _).mpr lexical.1).symm.trans
      ((original_file_decoder_iff_actual_written_file _ _).mpr auth))
  have clauseTape := (chain.allAt clause (by simp)).2.1
  rw [lexical.2.2,sameFile] at clauseTape
  have clauseOwn : clause.owner = i := (chain.allAt clause (by simp)).1.trans ownerRes
  obtain ⟨other,origin,otherOwn,_,otherSite,otherId,_⟩ := clSite
  have sameMark := origins_unique_at_owner_and_site
    (member_of_exact_children_is_source clauseTape).1 origin.1
    (clauseOwn.trans otherOwn.symm) (chain.clauseAt.trans otherSite.symm)
  have clauseId : clause.span.startByte = cl.id := by rw [sameMark,otherId]
  refine ⟨row,cl,eqn,res,t,head,arg,tail,clause,position,req,outs,hit,id,?_,
    clauseId,binders,got,on,chain⟩
  simp [span,rawSpanFor,whereAt,id]


theorem typed_impl_rhs_and_S2_reservation_agree_on_the_complete_token_start
    {b : ByteArray} {f : File} {q i : Nat} {c : Call} {s : Span}
    {d : Impl} {o : Output} {rows : List TypedRow} {p : S2.Prefix}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (raw : S2.checkPrefix b q p = true) (typed : checkOriginal b rows = true)
    (loc : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt))
    (ho : d.output = some o) :
    ∃ row eqn res t, rows[I116.priorImplCount f i]? = some row ∧
      row.declaration.associated = [eqn] ∧ S2.readReservation p i .implResult = some res ∧
      res.mark.span.startByte = eqn.id ∧ res.raw = res.mark.span ∧
      recoverLexicalTransfer b = some t ∧ (res.mark,res.raw) ∈ t.children ∧
      res.mark.owner = i ∧ res.mark.parent = .typeDecl := by
  have built : lowerOriginal b = some rows := by
    simpa only [checkOriginal,beq_iff_eq] using typed
  have ex := (lower_original_iff_exact_typed_table auth).mp built
  obtain ⟨row,position,source⟩ := ex.forward i s d loc
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,wa⟩ := source.2.2.2
  rw [WrittenAssociated,ho] at wa
  obtain ⟨eqn,ass,_,_,site⟩ := wa
  have rawExact := (S2.original_check_iff_independent_exact_prefix auth call).mp raw
  obtain ⟨res,hit,_,_,_,id,_,span,_⟩ :=
    same_source_equation_has_one_physical_reservation (k := .implResult) rawExact site
  obtain ⟨t,got,mem,owner,tag,parent⟩ :=
    S2.accepted_impl_reservation_is_a_direct_child_of_its_authored_type_declaration raw hit
  refine ⟨row,eqn,res,t,position,ass,hit,id,?_,got,mem,owner,parent⟩
  simp [span,rawSpanFor,tag]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S3
