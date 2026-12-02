import Yulang.GeneralDeclarativeI65I74SurfaceEnumPhysicalSupply586
import Yulang.GeneralDeclarativeI65I74SurfaceEnumChildRosterFacts586
import Yulang.GeneralDeclarativeI65I74SurfaceEnumElectionAlignment586

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

open RecursivePrincipal582.RootRouting584 (registryAddresses every_written_stage_entry_is_certified)

/-- The ordinary offer is computed from every retained child row, so
a repeated matching head cannot be mistaken for one match. -/
def enumOffer587 (head : Head) (child : Option ChildRows) : Offer :=
  match head,child with
  | .named _,_ => .mismatch
  | .list _,none => .applicable none
  | .list _,some packet =>
    match packet.rows.filterMap matchedChildOrdinal with
    | [] => .mismatch
    | [j] => .applicable (some j)
    | _ => .unsettled

def makeEnumRow587 (f : File) (name : String) (xs : List Receipt)
    (rg : RegistryReceipt) (j : Nat) : Option EnumRootRow := do
  let (d,src) ← (registryOrigins f)[j]?
  if src = rg.source ∧ rg.certified = true then
    let child ← match rg.whereClause with
      | none => some none
      | some cl => (findOriginalEnumParent xs j src).map (fun x => some (⟨x,writtenChildRows f cl.value.roleName name⟩ : ChildRows))
    return ⟨j,src,enumOffer587 d.head child,child⟩
  else none

def makeEnumRows587 (f : File) (root : Nat) (name : String) (xs : List Receipt) :
    List (RegistryReceipt × Nat) → Option (List EnumRootRow)
  | [] => some []
  | (rg,j)::tl => do
    if rg.declaration.role = key root then
      let r ← makeEnumRow587 f name xs rg j
      let tail ← makeEnumRows587 f root name xs tl
      return r::tail
    else makeEnumRows587 f root name xs tl

/-- All stage data come from the one original Tape, not a pre-elected
candidate, guessed nominal declaration metadata, or a recursive solution. -/
def routeWrittenEnum587 (t : Tape) : Option EnumRouting := do
  let f ← Source576.fileFromTape t
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let (root,_) ← p.call.rootRole
  match p.call.item with
  | .writtenEnum _ name _ =>
    let v ← readEnumOperand p
    let xs ← atStages p st
    let rows ← makeEnumRows587 f root name xs st.registry.zipIdx
    return ⟨v,rows,electFromEnumRows rows⟩
  | .earlierReturn .. => none

theorem actual_enum_row_retains_its_own_literal_child
    {f : File} {q root j : Nat} {c : Call} {t : Tape} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {rg : RegistryReceipt} {xs : List Receipt}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (emit : Emit574.emit f q = some t) (lp : Lower576.lower t = some p)
    (ls : Lower578.lower t = some st) (es : ExactStage f q c p st)
    (spelling : c.item.value = .variant name tag) (ev : readEnumOperand p = some v)
    (enumAt : EnumAt f v.enumSource name tag) (receipts : atStages p st = some xs)
    (atRow : st.registry[j]? = some rg) (role : rg.declaration.role = key root) :
    ∃ r, makeEnumRow587 f name xs rg j = some r ∧
      rootAddress r = (j,rg.source) ∧ ExactEnumRow f q c root p st v name tag r := by
  obtain ⟨d,loc,_,_,fields⟩ := es.exactRegistry j rg atRow
  have cert := every_written_stage_entry_is_certified sc es atRow
  have loc' : (registryOrigins f)[j]? = some (d,rg.source) := loc
  cases wh : rg.whereClause with
  | none =>
    have fwh : d.prereq = none := fields.symm.trans wh
    refine ⟨⟨j,rg.source,enumOffer587 d.head none,none⟩,?_,rfl,
      rg,d,atRow,loc,rfl,role,cert,?_,?_⟩
    · simp [makeEnumRow587,loc',cert,wh]
    · cases h : d.head <;> simp [enumOffer587,sourceOffer,h,fwh]
    · simp [fwh]
  | some cl =>
    have fwh : d.prereq = some cl := fields.symm.trans wh
    obtain ⟨ys,x,_,hstage,found,hx,hord,hsrc,hspan,hrole,link⟩ :=
      same_original_enum_parent_selects_its_own_literal_typed_child sc ca rt emit lp ls es
        spelling ev atRow role wh
    have eq := Option.some.inj (hstage.symm.trans receipts)
    subst ys
    let child : ChildRows := ⟨x,writtenChildRows f cl.value.roleName name⟩
    refine ⟨⟨j,rg.source,enumOffer587 d.head (some child),some child⟩,?_,rfl,
      rg,d,atRow,loc,rfl,role,cert,?_,?_⟩
    · simp [makeEnumRow587,loc',cert,wh,found,child]
    · cases h : d.head <;>
        simp [enumOffer587,sourceOffer,h,fwh,child,
          written_child_matches_are_exactly_the_old_rigid_roster enumAt] <;> rfl
    · simpa only [fwh,child] using
        (show Original f q c x ∧ x.parent.registryOrdinal = j ∧
          x.parent.source = rg.source ∧ x.parent.clauseSpan = cl.span ∧
          x.parentRole = key root ∧ TypedWhereLink sourceClassifier f q c p x v name tag ∧
          writtenChildRows f cl.value.roleName name = writtenChildRows f cl.value.roleName name
          from ⟨hx,hord,hsrc,hspan,hrole,link,rfl⟩)

private theorem all_ordered_enum_rows587
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {v : EnumRead} {xs : List Receipt}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (emit : Emit574.emit f q = some t) (lp : Lower576.lower t = some p)
    (ls : Lower578.lower t = some st) (es : ExactStage f q c p st)
    (spelling : c.item.value = .variant name tag) (ev : readEnumOperand p = some v)
    (enumAt : EnumAt f v.enumSource name tag) (receipts : atStages p st = some xs)
    (entries : List (RegistryReceipt × Nat))
    (atRow : ∀ y ∈ entries, st.registry[y.2]? = some y.1) :
    ∃ rows, makeEnumRows587 f root name xs entries = some rows ∧
      rows.map rootAddress = entries.filterMap (fun (rg,j) =>
        if rg.declaration.role = key root then some (j,rg.source) else none) ∧
      ∀ x ∈ rows, ExactEnumRow f q c root p st v name tag x := by
  induction entries with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons y tail ih =>
    obtain ⟨rg,j⟩ := y
    obtain ⟨rows,run,addr,each⟩ := ih (fun w mem => atRow w (List.mem_cons_of_mem _ mem))
    by_cases role : rg.declaration.role = key root
    · obtain ⟨r,rr,addrR,exactR⟩ := actual_enum_row_retains_its_own_literal_child
        sc ca rt emit lp ls es spelling ev enumAt receipts (atRow (rg,j) List.mem_cons_self) role
      refine ⟨r::rows,by simp [makeEnumRows587,role,rr,run],by simp [role,addrR,addr],?_⟩
      intro a mem
      rcases List.mem_cons.mp mem with h | h
      · subst a
        exact exactR
      · exact each a h
    · exact ⟨rows,by simp [makeEnumRows587,role,run],by simpa [role] using addr,each⟩

theorem actual_written_enum_routes_exactly
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn name tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (emit : Emit574.emit f q = some t) (spell : c.item.value = .variant name tag) :
    ∃ p st out, routeWrittenEnum587 t = some out ∧ Lower576.lower t = some p ∧
      Lower578.lower t = some st ∧ ExactStage f q c p st ∧
      readEnumOperand p = some out.item ∧
      WrittenItem f q c (.writtenEnum out.item.enumSource name tag) ∧
      out.item.rawOrdinal = 1 ∧ out.item.slot = itemType q ∧
      out.item.constructorKey = key out.item.enumSource ∧ p.equations[0]? = some (RootRow q) ∧
      p.equations[1]? = some (NamedItemRow q out.item.enumSource) ∧
      out.rows.map rootAddress = registryAddresses root st ∧
      (∀ x ∈ out.rows, ExactEnumRow f q c root p st out.item name tag x) ∧
      out.elected = electFromEnumRows out.rows ∧
      ∀ sel, out.elected = some sel ↔ Selects f c sel := by
  obtain ⟨t0,xs,e0,ht,readBack,_⟩ :=
    Complete580.every_actual_source_has_exact_position_readback f q c sc ca
  have same := Option.some.inj (e0.symm.trans emit)
  subst t0
  obtain ⟨p,st,v,lp,ep,ls,es,ev,written,enumAt,raw,slot,k,first,second⟩ :=
    the_actual_enum_source_has_a_physical_read_even_without_where sc ca ht spell
  have rr := (ep.exactOccurrence.uniqueRootRole root rn).mpr rt
  have stBack : atStages p st = some xs := by simpa [read,lp,ls] using readBack
  obtain ⟨n,tg,synt⟩ := (enum_receipt_replays ev).1
  have item := ep.exactOccurrence.itemOrigin
  rw [synt] at item
  have names : name = n ∧ tag = tg ∧ EnumAt f v.enumSource name tag ∧
      SourceItem f c.item.value (.inl v.enumSource) := by
    simpa [WrittenItem,spell] using item
  obtain ⟨rfl,rfl,_,_⟩ := names
  obtain ⟨rows,run,order,orig⟩ := all_ordered_enum_rows587 sc ca rt emit lp ls es spell ev enumAt
    stBack st.registry.zipIdx (fun _ mem => List.mem_zipIdx_iff_getElem?.mp mem)
  refine ⟨p,st,⟨v,rows,electFromEnumRows rows⟩,?_,lp,ls,es,ev,written,raw,slot,k,
    first,second,order,orig,rfl,?_⟩
  · simp [routeWrittenEnum587,Source576.fileFromTape_exact ht,lp,ls,rr,synt,ev,stBack,run]
  · exact election_from_the_exact_enum_roster_agrees_with_independent_selects
      sc rt es enumAt spell order orig

theorem unchanged_surface_enum_root_roster_goal_holds : SurfaceEnumRootRosterGoal586 := by
  refine ⟨routeWrittenEnum587,?_⟩
  intro f q root c t rn name tag sc ca rt emit spell
  exact actual_written_enum_routes_exactly sc ca rt emit spell

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
