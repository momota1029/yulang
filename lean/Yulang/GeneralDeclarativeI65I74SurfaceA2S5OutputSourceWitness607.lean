import Yulang.GeneralDeclarativeI65I74SurfaceA2S5OutputRecover607
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootPreservation606

/-! Recover the real positive runtime premise from independent
authored position filters. Output terms are not used for matching. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (Located key)
open PreHead PreHead.Ground

private theorem authored_role_read_exact
    {f : File} {i j : Nat} {r : Role} (h : I116.authoredRoleAt f i = some (j,r)) :
    atStmt f j = some (.role r) := by
  unfold I116.authoredRoleAt at h
  cases loc : f.rows[i]? with
  | none => simp [loc] at h
  | some row =>
    cases tag : row.value with
    | role t =>
      simp [loc,tag] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [atStmt,loc,tag]
    | enum | impl | call | recursive => simp [loc,tag] at h

private theorem role_has_independent_source_entry {f : File} {i : Nat} {r : Role}
    (atRole : atStmt f i = some (.role r)) :
    (i,r) ∈ (I116.positions f).filterMap (I116.authoredRoleAt f) := by
  obtain ⟨loc,hit,tag⟩ := Option.map_eq_some_iff.mp atRole
  exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1,
    by simp [I116.authoredRoleAt,hit,tag]⟩

private theorem entry_has_independent_source_slot {f : File} {i : Nat} {s : SurfaceA1Goal570.Span}
    {d : Impl} (atRow : f.rows[i]? = some (⟨s,.impl d⟩ : Located Stmt)) :
    (⟨I116.priorImplCount f i,i,s,d⟩ : Entry) ∈ I116.authoredEntries f :=
  List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp atRow).1,
    S3.written_impl_entry_at atRow⟩

private theorem reference_root_is_its_unique_written_seat
    {f : File} {c : Call} {j : Nat} {r : Role} {d : Entry}
    (roleList : I116.eligibleRoles f c = [(j,r)])
    (rootList : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) = [d]) :
    UniqueWrittenSeat f c ⟨j,d.source,d.ordinal⟩ := by
  have roleMem : (j,r) ∈ I116.eligibleRoles f c := by simp [roleList]
  obtain ⟨rows,method⟩ := List.mem_filter.mp roleMem
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp rows
  have roleAt := authored_role_read_exact hit
  have rMethod : r.method = c.method := beq_iff_eq.mp (Bool.and_eq_true_iff.mp method).1
  have dMem : d ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) := by simp [rootList]
  obtain ⟨known,filter⟩ := List.mem_filter.mp dMem
  obtain ⟨k,_,dAt⟩ := List.mem_filterMap.mp known
  obtain ⟨loc,src,ord⟩ := S3.exact_impl_entry_has_written_source dAt
  have dStmt : atStmt f d.source = some (.impl d.declaration) := by simp [atStmt,src,loc]
  have cond : d.declaration.role = r.name ∧ d.declaration.method = c.method ∧
      isListHead d.declaration.head = true := by simpa [I116.appliesToReceiver,and_assoc] using filter
  have head : ∃ s, d.declaration.head = .list s := by
    cases shape : d.declaration.head with
    | named n => simp [shape,isListHead] at cond
    | list s => exact ⟨s,rfl⟩
  obtain ⟨v,hd⟩ := head
  have dOrd : d.ordinal = I116.priorImplCount f d.source := by rw [src]; exact ord
  refine ⟨⟨r,d.declaration,v,roleAt,dStmt,rMethod,cond.2.1,cond.1,hd,dOrd⟩,?_⟩
  intro s source
  obtain ⟨r0,d0,binder,rStmt,dStmt,rm,dm,name,shape,ordinal⟩ := source
  obtain ⟨located,atLoc,tag⟩ := Option.map_eq_some_iff.mp dStmt
  have rowAt : f.rows[s.implOwner]? = some (⟨located.span,.impl d0⟩ : Located Stmt) := by
    cases located
    simp_all
  let ent : Entry := ⟨I116.priorImplCount f s.implOwner,s.implOwner,located.span,d0⟩
  have eMem : ent ∈ I116.authoredEntries f := entry_has_independent_source_slot rowAt
  have filt : I116.appliesToReceiver r0.name c.method ent = true := by
    simp [I116.appliesToReceiver,ent,name,dm,shape,isListHead]
  have roleMem0 : (s.roleOwner,r0) ∈ I116.eligibleRoles f c := by
    apply List.mem_filter.mpr
    exact ⟨role_has_independent_source_entry rStmt,Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr rm,List.any_eq_true.mpr ⟨ent,eMem,filt⟩⟩⟩
  rw [roleList] at roleMem0
  have roleEq := Prod.mk.inj (List.mem_singleton.mp roleMem0)
  have leafMem : ent ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) :=
    List.mem_filter.mpr ⟨eMem,by simpa only [roleEq.2] using filt⟩
  rw [rootList] at leafMem
  have eq := List.mem_singleton.mp leafMem
  have so : s.implOwner = d.source := congrArg Entry.source eq
  have ar : I116.priorImplCount f s.implOwner = d.ordinal := congrArg Entry.ordinal eq
  have rank := ordinal.trans ar
  cases s
  congr
  all_goals first | exact roleEq.1 | exact so | exact rank


private theorem visible_entry_has_its_original_declaration {f : File} {a : Entry}
    (mem : a ∈ I116.authoredEntries f) :
    atStmt f a.source = some (.impl a.declaration) ∧ a.ordinal = I116.priorImplCount f a.source := by
  obtain ⟨i,_,read⟩ := List.mem_filterMap.mp mem
  obtain ⟨loc,owner,ord⟩ := S3.exact_impl_entry_has_written_source read
  exact ⟨by simp [atStmt,owner,loc],by rw [owner]; exact ord⟩

def ordinaryChildFilter (f : File) (w : Where) (n : String) : List Entry :=
  (I116.authoredEntries f).filter fun e => e.declaration.role == w.role &&
    e.declaration.head == .named n

private theorem directly_written_ground_child_attempt
    {f : File} {w : Where} {n : String} {i : Nat} {leaf : Entry}
    (atEnum : S3.EnumAt f n i) (mem : leaf ∈ ordinaryChildFilter f w n) :
    WrittenAttempt f w ⟨leaf.source,leaf.ordinal,.rigid (key i),true⟩ := by
  obtain ⟨listed,marked⟩ := List.mem_filter.mp mem
  obtain ⟨role,head⟩ := Bool.and_eq_true_iff.mp marked
  have same : leaf.declaration.head = .named n := beq_iff_eq.mp head
  obtain ⟨atLeaf,ord⟩ := visible_entry_has_its_original_declaration listed
  refine ⟨leaf.declaration,atLeaf,beq_iff_eq.mp role,ord,?_⟩
  rw [same]
  obtain ⟨t,enumAt⟩ := atEnum
  exact ⟨i,t,enumAt,rfl⟩

private theorem true_ground_attempt_comes_from_the_independent_child_filter
    {f : File} {w : Where} {n t : String} {i : Nat} {a : Attempt}
    (enumAt : atStmt f i = some (.enum n t))
    (member : WrittenAttempt f w a) (rigid : a.expected = .rigid (key i)) :
    ∃ e ∈ ordinaryChildFilter f w n, e.source = a.implOwner ∧ e.ordinal = a.implOrdinal := by
  obtain ⟨d,atLeaf,r,ord,expected⟩ := member
  have head : d.head = .named n := by
    cases tag : d.head with
    | list v => simp [WrittenExpected,tag,rigid] at expected
    | named piece =>
      rw [tag] at expected
      obtain ⟨j,t',orig,exp⟩ := expected
      have eqk : key i = key j := ExpectedHead.rigid.inj (rigid.symm.trans exp)
      have same : i = j := by simp [key] at eqk; exact eqk
      subst j
      exact congrArg SurfaceA1Goal570.Head.named
        (Stmt.enum.inj (Option.some.inj (orig.symm.trans enumAt))).1
  obtain ⟨loc,hit,value⟩ := Option.map_eq_some_iff.mp atLeaf
  have atRow : f.rows[a.implOwner]? = some (⟨loc.span,.impl d⟩ : Located Stmt) := by
    cases loc
    simp_all
  let entry : Entry := ⟨I116.priorImplCount f a.implOwner,a.implOwner,loc.span,d⟩
  exact ⟨entry,List.mem_filter.mpr ⟨entry_has_independent_source_slot atRow,
      by simp [entry,r,head]⟩,rfl,ord.symm⟩

private theorem true_ground_list_is_the_single_written_child
    {f : File} {w : Where} {n t : String} {i k port : Nat} {leaf : Entry} {attempts : List Attempt}
    (atEnum : atStmt f i = some (.enum n t)) (expected : k = key i)
    (source : ordinaryChildFilter f w n = [leaf])
    (marks : ∀ a, a ∈ attempts ↔ WrittenAttempt f w a ∧ CorrectMark (.named i k port) a)
    (ord : attempts.Pairwise (fun a b => a.implOrdinal < b.implOrdinal)) :
    attempts.filter Attempt.affirmed = [⟨leaf.source,leaf.ordinal,.rigid k,true⟩] := by
  subst k
  let wanted : Attempt := ⟨leaf.source,leaf.ordinal,.rigid (key i),true⟩
  have inSource : leaf ∈ ordinaryChildFilter f w n := by simp [source]
  have applyMark : CorrectMark (.named i (key i) port) wanted := by
    refine ⟨fun _ => ⟨i,key i,port,rfl,rfl⟩,?_⟩
    intro _
    rfl
  have present : wanted ∈ attempts.filter Attempt.affirmed :=
    List.mem_filter.mpr ⟨(marks wanted).mpr ⟨directly_written_ground_child_attempt ⟨t,atEnum⟩ inSource,applyMark⟩,rfl⟩
  have forced : ∀ a ∈ attempts.filter Attempt.affirmed, a = wanted := by
    intro a inList
    obtain ⟨old,yes⟩ := List.mem_filter.mp inList
    obtain ⟨written,correct⟩ := (marks a).mp old
    obtain ⟨j,ctor,q,head,exp⟩ := correct.mp yes
    have sameCtor := (OuterRead.named.inj head).2.1
    have shape : a.expected = .rigid (key i) := exp.trans (congrArg ExpectedHead.rigid sameCtor.symm)
    obtain ⟨e,atE,eOwner,eOrd⟩ := true_ground_attempt_comes_from_the_independent_child_filter atEnum written shape
    rw [source] at atE
    have same := List.mem_singleton.mp atE
    subst e
    cases a
    congr
    all_goals first | exact eOwner.symm | exact eOrd.symm | exact shape | exact yes
  have strict := ord.filter Attempt.affirmed
  cases filtered : attempts.filter Attempt.affirmed with
  | nil => simp [filtered] at present
  | cons a rest =>
    have first := forced a (by simp [filtered])
    cases rest with
    | nil => simp [first,wanted]
    | cons b more =>
      have second := forced b (by simp [filtered])
      rw [filtered,first,second] at strict
      exact False.elim ((Nat.lt_irrefl _) ((List.pairwise_cons.mp strict).1 wanted (by simp)))

private theorem parent_where_at_single_physical_root
    {f : File} {q : Nat} {c : Call} {b : ByteArray} {p : Prepared} {ss : List Seat}
    {d : Demand} {r : Entry} {j : Nat} {w prior : Where}
    (parent : atStmt f r.source = some (.impl r.declaration))
    (clause : r.declaration.whereClause = some w)
    (ours : ss = [⟨j,r.source,r.ordinal⟩])
    (theirs : ss = [d.parent]) (demand : WrittenDemand b f q c p d prior) : prior = w := by
  have seat := (List.cons.inj (ours.symm.trans theirs)).1
  have owner : r.source = d.parent.implOwner := congrArg Seat.implOwner seat
  obtain ⟨row,_,_,_,_,receipt,_⟩ := demand
  obtain ⟨impl,loc,found⟩ := receipt.body
  have atImpl : atStmt f d.parent.implOwner = some (.impl impl) := by simp [atStmt,loc]
  rw [← owner] at atImpl
  have same := Stmt.impl.inj (Option.some.inj (atImpl.symm.trans parent))
  subst impl
  exact Option.some.inj (found.symm.trans clause)

/-- The positive input premise of the output stage can be constructed
from a ground original source and the independent I116 position filters. -/
theorem original_ground_singleton_reference_supplies_a_computed_child
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {j : Nat} {r : Role}
    {root leaf : Entry} {w : Where} {n t : String}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (roleList : I116.eligibleRoles f c = [(j,r)])
    (rootList : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) = [root])
    (whereAt : root.declaration.whereClause = some w)
    (operand : c.operand = .variant n t)
    (leafList : ordinaryChildFilter f w n = [leaf]) :
    ∃ child, readSoleOrdinaryChild b q = some child := by
  have choose : I116.sourceHeadPick f c = some ⟨root,some leaf⟩ := by
    have actualFilter := leafList
    unfold ordinaryChildFilter at actualFilter
    simp [I116.sourceHeadPick,roleList,rootList,whereAt,operand,actualFilter]
  obtain ⟨old,guard,oldRun⟩ := independent_i116_source_pick_survives_the_scoped_root_gate auth call choose
  obtain ⟨p,ss,real,roster,exactRoster,actual,source⟩ :=
    unchanged_scoped_s5b_original_first_inspection_holds b f q c auth call
  have same := Option.some.inj (actual.symm.trans oldRun)
  subst real
  have one := (exact_roster_is_singleton_iff_unique_authored_seat exactRoster _).mpr
    (reference_root_is_its_unique_written_seat roleList rootList)
  have parentMem : root ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) := by
    rw [rootList]
    simp
  have parent := (visible_entry_has_its_original_declaration (List.mem_filter.mp parentMem).1).1
  cases old with
  | noUniqueRoot => exact False.elim (source _ one)
  | noWrittenWhere seat =>
    obtain ⟨singleton,_,d,_,atDecl,noWhere⟩ := source
    have seatEq := (List.cons.inj (one.symm.trans singleton)).1
    have owner : root.source = seat.implOwner := congrArg Seat.implOwner seatEq
    rw [← owner] at atDecl
    have castD := Stmt.impl.inj (Option.some.inj (atDecl.symm.trans parent))
    subst d
    rw [whereAt] at noWhere
    contradiction
  | noChildHead d =>
    obtain ⟨singleton,prior,stamped,absent⟩ := source
    have priorEq := parent_where_at_single_physical_root parent whereAt one singleton stamped
    subst prior
    have input := exactRoster.prepared.scheme.itemExact
    cases picked : p.scheme.item with
    | recursive k rec =>
      rw [picked] at input
      obtain ⟨_,_,x,isRec⟩ := input
      rw [operand] at isRec
      contradiction
    | named i v tag =>
      rw [picked] at input
      have sameName := (SurfaceA1Goal570.Operand.variant.inj (input.1.symm.trans operand)).1
      have atEnum : S3.EnumAt f n i := ⟨tag,by simpa only [sameName] using input.2⟩
      have pos : leaf ∈ ordinaryChildFilter f w n := by simp [leafList]
      exact False.elim (absent _ (directly_written_ground_child_attempt atEnum pos))
  | inspected d outer attempts =>
    obtain ⟨singleton,prior,stamped,shape,_,marks,ord⟩ := source
    have priorEq := parent_where_at_single_physical_root parent whereAt one singleton stamped
    subst prior
    cases outer with
    | recordRoot i l ep port =>
      obtain ⟨_,_,_,_,_,isRec,_,_,_,_,_⟩ := shape
      rw [operand] at isRec
      contradiction
    | named i k port =>
      obtain ⟨v,tag,_,atEnum,entry,ctor,_,_⟩ := shape
      obtain ⟨eqN,eqT⟩ := SurfaceA1Goal570.Operand.variant.inj (entry.symm.trans operand)
      have oldName : atStmt f i = some (.enum n t) := by simpa only [eqN,eqT] using atEnum
      have oneChild := true_ground_list_is_the_single_written_child oldName ctor leafList marks ord
      obtain ⟨_,_,_,row,_,_,_,_,ready,_,_,_,_,_⟩ :=
        original_single_ground_child_supplies_its_actual_typed_source_row auth call guard oneChild
      exact ⟨_,ready⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
