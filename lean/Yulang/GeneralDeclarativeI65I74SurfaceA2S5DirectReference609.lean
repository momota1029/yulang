import Yulang.GeneralDeclarativeI65I74SurfaceA2S5DirectRoot609
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootPreservation606

/-! The original position-based I116 no-child selection reaches the
real guard, including a recursive item that the root never demanded. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
open SurfaceA2Goal594 S1 S1.File596 S4 S5 PreHead
open SurfaceA1Goal570 (Located key)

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



private theorem no_child_reference_has_the_exact_original_filters
    {f : File} {c : Call} {root : Entry}
    (chosen : I116.sourceHeadPick f c = some ⟨root,none⟩) :
    ∃ j r, I116.eligibleRoles f c = [(j,r)] ∧
      (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) = [root] ∧
      root.declaration.whereClause = none := by
  unfold I116.sourceHeadPick at chosen
  cases roles : I116.eligibleRoles f c with
  | nil => simp [roles] at chosen
  | cons h tail =>
    cases tail with
    | cons k rest => simp [roles] at chosen
    | nil =>
      obtain ⟨j,r⟩ := h
      cases candidates : (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) with
      | nil => simp [roles,candidates] at chosen
      | cons e tail =>
        cases tail with
        | cons alt rest => simp [roles,candidates] at chosen
        | nil =>
          cases whereAt : e.declaration.whereClause with
          | none =>
            simp [roles,candidates,whereAt] at chosen
            subst e
            exact ⟨j,r,rfl,candidates,whereAt⟩
          | some w =>
            cases op : c.operand with
            | recCall n a => simp [roles,candidates,whereAt,op] at chosen
            | variant n tag =>
              cases leaf : (I116.authoredEntries f).filter
                  (fun a => a.declaration.role == w.role && a.declaration.head == .named n) with
              | nil => simp [roles,candidates,whereAt,op,leaf] at chosen
              | cons e leaves =>
                cases leaves <;> simp [roles,candidates,whereAt,op,leaf] at chosen

theorem i116_original_no_child_selection_reaches_the_actual_guarded_declaration
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {root : Entry}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (picked : I116.sourceHeadPick f c = some ⟨root,none⟩) :
    ∃ p read, readDirectRoot b q = some read ∧
      rosterOriginal b q = some (p,[read.seat]) ∧ ExactDirectRoot b f q c p read ∧
      read.seat.implOwner = root.source ∧ read.seat.ordinal = root.ordinal ∧
      f.rows[root.source]? = some (⟨root.span,.impl root.declaration⟩ : Located Stmt) := by
  obtain ⟨j,r,roles,roots,noWhere⟩ := no_child_reference_has_the_exact_original_filters picked
  have unique := reference_root_is_its_unique_written_seat roles roots
  let s : Seat := ⟨j,root.source,root.ordinal⟩
  have hit : root ∈ (I116.authoredEntries f).filter (I116.appliesToReceiver r.name c.method) := by
    rw [roots]
    simp
  obtain ⟨i,_,atRoot⟩ := List.mem_filterMap.mp (List.mem_filter.mp hit).1
  obtain ⟨source,position,_⟩ := S3.exact_impl_entry_has_written_source atRoot
  have rootAt : f.rows[root.source]? = some (⟨root.span,.impl root.declaration⟩ : Located Stmt) := by
    rw [position]
    exact source
  have rowAt : atStmt f root.source = some (.impl root.declaration) := by simp [atStmt,rootAt]
  obtain ⟨actual,guard,run⟩ := independent_i116_source_pick_survives_the_scoped_root_gate auth call picked
  obtain ⟨p,ss,trace,_,ex,original,meaning⟩ :=
    unchanged_scoped_s5b_original_first_inspection_holds b f q c auth call
  have same := Option.some.inj (original.symm.trans run)
  subst trace
  have one : ss = [s] := (exact_roster_is_singleton_iff_unique_authored_seat ex _).mpr unique
  have exactly : actual = .noWrittenWhere s := by
    cases actual with
    | noUniqueRoot => exact False.elim (meaning s one)
    | noWrittenWhere prior =>
      have eq : prior = s := (List.cons.inj (meaning.1.symm.trans one)).1
      subst prior
      rfl
    | noChildHead d =>
      obtain ⟨actualOne,w,found,_⟩ := meaning
      have eq : d.parent = s := (List.cons.inj (actualOne.symm.trans one)).1
      obtain ⟨row,_,_,_,_,receipt,_⟩ := found
      obtain ⟨this,loc,hasWhere⟩ := receipt.body
      have h : atStmt f d.parent.implOwner = some (.impl this) := by simp [atStmt,loc]
      rw [eq] at h
      have eqD := Stmt.impl.inj (Option.some.inj (rowAt.symm.trans h))
      subst this
      rw [noWhere] at hasWhere
      contradiction
    | inspected d h a =>
      obtain ⟨actualOne,w,found,_⟩ := meaning
      have eq : d.parent = s := (List.cons.inj (actualOne.symm.trans one)).1
      obtain ⟨row,_,_,_,_,receipt,_⟩ := found
      obtain ⟨this,loc,hasWhere⟩ := receipt.body
      have hit' : atStmt f d.parent.implOwner = some (.impl this) := by simp [atStmt,loc]
      rw [eq] at hit'
      have eqD := Stmt.impl.inj (Option.some.inj (rowAt.symm.trans hit'))
      subst this
      rw [noWhere] at hasWhere
      contradiction
  rw [exactly] at guard
  obtain ⟨prepared,answer,roster,ran,owner,fact⟩ :=
    actual_childless_guard_recovers_the_original_no_where_declaration auth call guard
  exact ⟨prepared,answer,ran,owner.symm ▸ roster,fact,
    congrArg Seat.implOwner owner,congrArg Seat.ordinal owner,rootAt⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Childless
