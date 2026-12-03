import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RoleIdentity602

/-! Compile and reflect one authored seat, before any where or result
information is interpreted. The direct relation uses physical source
positions, not the typed-table enumeration. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located key listKey)

private theorem known_typed_list_seat
    {f : File} {c : Call} {row : S3.TypedRow} {role : Role}
    {i v : Nat} (roleCode : row.declaration.role = key i)
    (roleAt : atStmt f i = some (.role role))
    (head : row.declaration.head = [.app listKey [.var v]]) :
    seatOf f c row =
      if role.method = c.method then some ⟨i,row.source,row.ordinal⟩ else none := by
  have code : key i - 16 = i := by simp [key]
  simp [seatOf,roleCode,code,roleAt,head]

private theorem known_typed_named_impl_has_no_seat
    {f : File} {c : Call} {row : S3.TypedRow} {role : Role}
    {i ctor : Nat} (roleCode : row.declaration.role = key i)
    (roleAt : atStmt f i = some (.role role))
    (head : row.declaration.head = [.app ctor []]) : seatOf f c row = none := by
  have code : key i - 16 = i := by simp [key]
  simp [seatOf,roleCode,code,roleAt,head]

theorem computed_seat_of_written_row_gives_direct_original_seat
    {f : File} {c : Call} {i : Nat} {sp : Span} {d : Impl}
    {row : S3.TypedRow} {s : Seat}
    (loc : f.rows[i]? = some (⟨sp,.impl d⟩ : Located Stmt))
    (written : S3.WrittenRow f i sp d row)
    (hit : seatOf f c row = some s) :
    WrittenListSeat f c s ∧ s.implOwner = i := by
  obtain ⟨source,rank,span,j,r,h,role,meth,_,roleCode,_,head,patt,_,_⟩ := written
  have implAt : atStmt f i = some (.impl d) := by simp [atStmt,loc]
  cases hd : d.head with
  | named name =>
    rw [hd] at patt
    obtain ⟨k,_,eq⟩ := patt
    have bad := known_typed_named_impl_has_no_seat (c := c) roleCode role.1 (by rw [head,eq])
    rw [bad] at hit
    contradiction
  | list v =>
    rw [hd] at patt
    have hp : h = .app listKey [.var (key i)] := patt
    rw [known_typed_list_seat roleCode role.1 (by rw [head,hp])] at hit
    by_cases good : r.method = c.method
    · simp only [good,ite_true,Option.some.injEq] at hit
      subst s
      exact ⟨⟨r,d,v,role.1,source.symm ▸ implAt,good,meth.symm.trans good,
        role.2.symm,hd,by rw [source]; exact rank⟩,source⟩
    · simp [good] at hit

theorem direct_original_seat_is_computed_from_its_written_row
    {f : File} {c : Call} {i : Nat} {sp : Span} {d : Impl}
    {row : S3.TypedRow} {s : Seat}
    (scope : SyntaxScope f)
    (loc : f.rows[i]? = some (⟨sp,.impl d⟩ : Located Stmt))
    (written : S3.WrittenRow f i sp d row)
    (existsSeat : WrittenListSeat f c s) (owner : s.implOwner = i) :
    seatOf f c row = some s := by
  obtain ⟨role,decl,v,roleAt,implAt,good,_,named,hd,rank⟩ := existsSeat
  have implHere : atStmt f i = some (.impl d) := by simp [atStmt,loc]
  rw [owner] at implAt
  have declSame := Stmt.impl.inj (Option.some.inj (implAt.symm.trans implHere))
  subst decl
  obtain ⟨source,ordinal,span,j,r,h,roleWritten,meth,_,code,_,typed,patt,_,_⟩ := written
  have roleSame : j = s.roleOwner :=
    two_written_positions_of_same_role_name_agree scope roleWritten.1 roleAt (roleWritten.2.trans named)
  have actualRole : r = role := by
    rw [roleSame] at roleWritten
    exact Stmt.role.inj (Option.some.inj (roleWritten.1.symm.trans roleAt))
  subst r
  rw [hd] at patt
  have hp : h = .app listKey [.var (key i)] := patt
  rw [known_typed_list_seat code roleWritten.1 (by rw [typed,hp])]
  simp only [good,ite_true]
  have exactRank : row.ordinal = s.ordinal := by
    rw [ordinal,rank,owner]
    rfl
  cases s
  simp_all

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
