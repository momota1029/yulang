import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRoster587
import Yulang.GeneralDeclarativeI65I74SurfaceS3Boundary577

/-! Read both bodies at their actual ordinals. This is a supply lemma
after an ordinary enum election, not a full checker or body typing. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open Boundary577

def enumBodiesAt587 (p : TypedPrefix) (st : Stage) (sel : Election) : Option SelectedReport := do
  let parent ← st.registry[sel.rootOrdinal]?
  let body : BodyOrigin := ⟨parent.source,sel.rootOrdinal,parent.rhs⟩
  match parent.whereClause,sel.childOrdinal with
  | none,none => return ⟨p.call.callSpan,.node (key parent.source) [],body,none,[]⟩
  | some cl,some j =>
    let leaf ← st.registry[j]?
    return ⟨p.call.callSpan,.node (key parent.source) [.node (key leaf.source) []],
      body,some (0,cl.span,⟨leaf.source,j,leaf.rhs⟩),[]⟩
  | _,_ => none

theorem elected_enum_has_an_applicable_original_row
    {rows : List EnumRootRow} {sel : Election}
    (election : electFromEnumRows rows = some sel) :
    ∃ row ∈ rows, row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable sel.childOrdinal := by
  let get := fun x : EnumRootRow => match x.offer with
    | .applicable ch => some (⟨x.ordinal,ch⟩ : Election)
    | _ => none
  unfold electFromEnumRows at election
  split at election
  · contradiction
  · change (match rows.filterMap get with | [j] => some j | _ => none) = some sel at election
    cases kept : rows.filterMap get with
    | nil => simp [kept] at election
    | cons j tl =>
      cases tl with
      | cons k tl => simp [kept] at election
      | nil =>
        have isSel : j = sel := Option.some.inj (by simpa only [kept] using election)
        subst j
        obtain ⟨row,mem,s⟩ := List.mem_filterMap.mp (kept.symm ▸ (List.mem_cons_self : sel ∈ [sel]))
        cases ofr : row.offer with
        | mismatch => simp [get,ofr] at s
        | unsettled => simp [get,ofr] at s
        | applicable ch =>
          have eq : (⟨row.ordinal,ch⟩ : Election) = sel := Option.some.inj (by simpa only [get,ofr] using s)
          exact ⟨row,mem,congrArg Election.rootOrdinal eq,ofr.trans (congrArg (Offer.applicable ∘ Election.childOrdinal) eq)⟩

theorem an_actual_rigid_child_has_an_original_impl
    {f : File} {role name tag : String} {i j : Nat}
    (loc : EnumAt f i name tag) (mem : j ∈ rigidRoster f role i) :
    ∃ src d, LookupImpl f j src d ∧ d.roleName = role ∧ d.head = .named name := by
  unfold rigidRoster at mem
  rw [show atStmt f i = some (.enum name tag) from loc] at mem
  obtain ⟨⟨⟨d,src⟩,k⟩,found,result⟩ := List.mem_filterMap.mp mem
  by_cases valid : d.roleName = role ∧ d.head = .named name
  · have e : k = j := Option.some.inj (by simpa [valid] using result)
    subst k
    exact ⟨src,d,List.mem_zipIdx_iff_getElem?.mp found,valid⟩
  · simp [valid] at result

theorem original_applicable_offer_has_just_its_actual_where
    {f : File} {d : Impl} {i : Nat} {ch : Option Nat}
    (ofr : sourceOffer f (.inl i) d = .applicable ch) :
    match ch with
    | none => d.prereq = none
    | some j => ∃ cl, d.prereq = some cl ∧ rigidRoster f cl.value.roleName i = [j] := by
  cases head : d.head with
  | named n => simp [sourceOffer,head] at ofr
  | list v =>
    cases hc : d.prereq with
    | none =>
      have e : none = ch := Offer.applicable.inj (by simpa only [sourceOffer,head,hc] using ofr)
      subst ch
      rfl
    | some cl =>
      cases roster : rigidRoster f cl.value.roleName i with
      | nil => simp [sourceOffer,head,hc,roster] at ofr
      | cons j tail =>
        cases tail with
        | cons k more => simp [sourceOffer,head,hc,roster] at ofr
        | nil =>
          have e : some j = ch := Offer.applicable.inj (by simpa only [sourceOffer,head,hc,roster] using ofr)
          subst ch
          exact ⟨cl,rfl,roster⟩

theorem actual_enum_election_reads_both_original_bodies
    {f : File} {q root : Nat} {c : Call} {t : Tape} {name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {out : EnumRouting} {sel : Election}
    (pref : ExactPrefix f q c t p) (stage : ExactStage f q c p st)
    (loc : EnumAt f v.enumSource name tag)
    (each : ∀ x ∈ out.rows, ExactEnumRow f q c root p st v name tag x)
    (elected : electFromEnumRows out.rows = some sel) (independent : Selects f c sel) :
    ∃ rep, enumBodiesAt587 p st sel = some rep ∧ ExactSelectedReport f c sel rep.dictionary rep := by
  obtain ⟨x,mem,index,offer⟩ := elected_enum_has_an_applicable_original_row elected
  obtain ⟨r,d,atRow,atD,source,_,_,matchOffer,_⟩ := each x mem
  rw [index] at atRow atD
  rw [←source] at atD
  obtain ⟨d',atD',_,rhs,clause⟩ := stage.exactRegistry sel.rootOrdinal r atRow
  have same : d' = d := (Prod.mk.inj (Option.some.inj (atD'.symm.trans atD))).1
  subst d'
  have cp : p.call.callSpan = c.site := pref.exactOccurrence.callSpan
  have aligned := matchOffer.symm.trans offer
  cases ch : sel.childOrdinal with
  | none =>
    rw [ch] at aligned
    have h := original_applicable_offer_has_just_its_actual_where aligned
    let rep : SelectedReport := ⟨p.call.callSpan,.node (key r.source) [],
      ⟨r.source,sel.rootOrdinal,r.rhs⟩,none,[]⟩
    have empty := clause.trans h
    refine ⟨rep,by simp [enumBodiesAt587,atRow,ch,empty,rep],independent,?_,cp,rfl,rfl,
      ⟨d,atD,rfl,rhs⟩,?_⟩
    · exact ⟨r.source,d,atD,by simp [ch,rep]⟩
    · simp [ch,rep]
  | some j =>
    rw [ch] at aligned
    have h := original_applicable_offer_has_just_its_actual_where aligned
    obtain ⟨cl,written,roster⟩ := h
    obtain ⟨src,child,childAt,_,_⟩ := an_actual_rigid_child_has_an_original_impl loc
      (roster.symm ▸ (List.mem_cons_self : j ∈ [j]))
    obtain ⟨s,leaf,lsrc,_,lrhs,_⟩ := original_ordinal_is_covered stage childAt
    let body : BodyOrigin := ⟨s.source,j,s.rhs⟩
    let rep : SelectedReport := ⟨p.call.callSpan,.node (key r.source) [.node (key s.source) []],
      ⟨r.source,sel.rootOrdinal,r.rhs⟩,some (0,cl.span,body),[]⟩
    have fwh := clause.trans written
    refine ⟨rep,by simp [enumBodiesAt587,atRow,ch,fwh,leaf,body,rep],independent,?_,cp,rfl,rfl,
      ⟨d,atD,rfl,rhs⟩,?_⟩
    · refine ⟨r.source,d,atD,?_⟩
      rw [ch]
      exact ⟨src,child,childAt,by simp [rep,lsrc]⟩
    · rw [ch]
      exact ⟨d,cl,body,atD,written,rfl,⟨child,by simpa only [body,lsrc] using childAt,rfl,lrhs⟩⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
