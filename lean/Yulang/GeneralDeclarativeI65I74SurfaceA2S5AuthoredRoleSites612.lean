import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PreparedEntry611

/-! The role eligibility enumeration reused by the file entry has
a direct relation on authored source positions. This comparison is
about belonging to the set of roles; it does not collapse two
eligible implementation seats of one role into a unique selection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (Located)

def DirectRoleSite (f : File) (c : Call) (i : Nat) (r : Role) : Prop :=
  atStmt f i = some (.role r) ∧ r.method = c.method ∧
    ∃ j d binder, atStmt f j = some (.impl d) ∧
      d.role = r.name ∧ d.method = c.method ∧ d.head = .list binder

private theorem authored_role_position_is_exact
    {f : File} {i j : Nat} {r : Role} :
    I116.authoredRoleAt f j = some (i,r) ↔
      j = i ∧ atStmt f i = some (.role r) := by
  have fact : I116.authoredRoleAt f j = (atStmt f j).bind (fun x =>
      match x with | .role a => some (j,a) | _ => none) := by
    cases hit : f.rows[j]? <;> simp [I116.authoredRoleAt,atStmt,hit] <;> rfl
  rw [fact]
  by_cases eq : j = i
  · subst j
    cases stmt : atStmt f i with
    | none => simp
    | some val => cases val <;> simp
  · cases stmt : atStmt f j with
    | none => simp [eq]
    | some val => cases val <;> simp [eq]

private theorem matching_authored_entry_is_exactly_a_written_list_impl
    {f : File} {role meth : String} :
    (∃ a ∈ I116.authoredEntries f, I116.appliesToReceiver role meth a = true) ↔
      ∃ j d x, atStmt f j = some (.impl d) ∧ d.role = role ∧ d.method = meth ∧ d.head = .list x := by
  constructor
  · rintro ⟨a,mem,ok⟩
    obtain ⟨j,_,which⟩ := List.mem_filterMap.mp mem
    cases found : f.rows[j]? with
    | none => simp [I116.authoredEntryAt,found] at which
    | some row =>
      cases choice : row.value <;> simp [I116.authoredEntryAt,found,choice] at which
      rename_i d
      subst a
      simp only [I116.appliesToReceiver,Bool.and_eq_true_iff,beq_iff_eq] at ok
      obtain ⟨⟨roleEq,methEq⟩,isList⟩ := ok
      cases h : d.head with
      | named _ => simp [isListHead,h] at isList
      | list x => exact ⟨j,d,x,by simp [atStmt,found,choice],roleEq,methEq,h⟩
  · rintro ⟨j,d,x,hit,roleEq,methEq,h⟩
    obtain ⟨row,loc,tag⟩ := Option.map_eq_some_iff.mp hit
    have physical : f.rows[j]? = some (⟨row.span,.impl d⟩ : Located Stmt) := by
      cases row
      simp_all
    let out : Entry := ⟨I116.priorImplCount f j,j,row.span,d⟩
    refine ⟨out,?_,by simp [I116.appliesToReceiver,out,roleEq,methEq,h,isListHead]⟩
    exact List.mem_filterMap.mpr ⟨j,List.mem_range.mpr (List.getElem?_eq_some_iff.mp loc).1,
      S3.written_impl_entry_at physical⟩

theorem i116_eligible_role_is_exactly_a_direct_authored_role_site
    {f : File} {c : Call} {i : Nat} {r : Role} :
    (i,r) ∈ I116.eligibleRoles f c ↔ DirectRoleSite f c i r := by
  constructor
  · intro member
    obtain ⟨seen,test⟩ := List.mem_filter.mp member
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp seen
    obtain ⟨_,written⟩ := authored_role_position_is_exact.mp eq
    obtain ⟨meth,impl⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨written,beq_iff_eq.mp meth,
      matching_authored_entry_is_exactly_a_written_list_impl.mp (List.any_eq_true.mp impl)⟩
  · rintro ⟨written,method,impl⟩
    have idx : i ∈ I116.positions f := by
      obtain ⟨_,hit,_⟩ := Option.map_eq_some_iff.mp written
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).1
    refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨i,idx,authored_role_position_is_exact.mpr ⟨rfl,written⟩⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr method,
      List.any_eq_true.mpr (matching_authored_entry_is_exactly_a_written_list_impl.mpr impl)⟩

theorem direct_authored_role_at_a_site_iff_it_owns_an_exact_ordinary_seat
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat}
    {i : Nat} {r : Role}
    (exactRoster : ExactOriginalRoster b f q c p ss) :
    (i,r) ∈ I116.eligibleRoles f c ↔ atStmt f i = some (.role r) ∧ ∃ seat ∈ ss, seat.roleOwner = i := by
  rw [i116_eligible_role_is_exactly_a_direct_authored_role_site]
  constructor
  · rintro ⟨site,meth,j,d,x,atImpl,owner,implMethod,head⟩
    let s : Seat := ⟨i,j,I116.priorImplCount f j⟩
    have written : WrittenListSeat f c s :=
      ⟨r,d,x,site,atImpl,meth,implMethod,owner,head,rfl⟩
    exact ⟨site,s,(exactRoster.membership s).mpr written,rfl⟩
  · rintro ⟨site,s,mem,rfl⟩
    obtain ⟨who,d,x,known,impl,roleMeth,implMeth,owner,head,_⟩ := (exactRoster.membership s).mp mem
    have same : who = r := Stmt.role.inj (Option.some.inj (known.symm.trans site))
    subst who
    exact ⟨site,roleMeth,s.implOwner,d,x,impl,owner,implMeth,head⟩

theorem actual_typed_roster_and_independently_enumerated_roles_have_the_same_sites
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {ss : List Seat}
    (exactRoster : ExactOriginalRoster b f q c p ss) (i : Nat) :
    i ∈ (I116.eligibleRoles f c).map Prod.fst ↔ i ∈ ss.map Seat.roleOwner := by
  constructor
  · intro h
    obtain ⟨⟨j,r⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,s,atS,owner⟩ :=
      (direct_authored_role_at_a_site_iff_it_owns_an_exact_ordinary_seat exactRoster).mp mem
    exact List.mem_map.mpr ⟨s,atS,owner⟩
  · intro h
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨r,_,_,site,_,_,_,_,_,_⟩ := (exactRoster.membership s).mp mem
    exact List.mem_map.mpr ⟨(s.roleOwner,r),
      (direct_authored_role_at_a_site_iff_it_owns_an_exact_ordinary_seat exactRoster).mpr
        ⟨site,s,mem,rfl⟩,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.OnePrep612
