import Yulang.GeneralDeclarativeI65I74SurfaceA2I118TapeUnique620
import Yulang.GeneralDeclarativeI65I74SurfaceA2S3Positions600

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
open SurfaceA1Goal570 (Located)
open S5.Inspect.OnePrep612 (DirectRoleSite i116_eligible_role_is_exactly_a_direct_authored_role_site)
open S5.Inspect.RoleScan613 (orderedRoleOwners ordered_role_owners_are_strictly_increasing
  ordered_role_owner_occurs_iff_an_implementation_uses_it original_role_indices_are_strictly_increasing)

theorem projected_written_impl {f : File2} {i : Nat} {a : Located Row} {d : Impl}
    (h : WrittenImplAt f i a d) :
    f.base.rows[i]? = some (⟨a.span,.impl d⟩ : Located Stmt) := by
  unfold File2.base
  rw [List.getElem?_map,h.1]
  simp [h.2]

theorem new_mark_reads_legacy_s3_impl_ordinal {f : File2} {i : Nat} {a : Located Row} {d : Impl}
    (h : WrittenImplAt f i a d) :
    I116.authoredEntryAt f.base i = some ⟨I116.priorImplCount f.base i,i,a.span,d⟩ :=
  S3.written_impl_entry_at (projected_written_impl h)

def MarkedRole (f : File2) (c : Call) (j : Nat) (r : Role) : Prop :=
  atStmt f.base j = some (.role r) ∧ r.method = c.method ∧
    ∃ m ∈ tape f (.root c.method), m.hit = true ∧
      ∃ a d, WrittenImplAt f m.owner a d ∧ d.role = r.name ∧ d.method = c.method

theorem c612_direct_role_is_exactly_a_positive_tape_site
    {f : File2} {c : Call} {j : Nat} {r : Role} :
    DirectRoleSite f.base c j r ↔ MarkedRole f c j r := by
  constructor
  · rintro ⟨role,method,i,d,v,atI,own,meth,head⟩
    have impl : ∃ a, WrittenImplAt f i a d := by
      unfold atStmt File2.base at atI
      rw [List.getElem?_map] at atI
      cases ha : f.rows[i]? with
      | none => simp [ha] at atI
      | some a => exact ⟨a,ha,by simpa [ha] using atI⟩
    obtain ⟨a,at'⟩ := impl
    let m : SeatMark := ⟨i,I116.priorImplCount f.base i,true⟩
    have seat : AtSeat f (.root c.method) m := by
      exact ⟨a,d,at',rfl,⟨j,r,role,own.symm,method⟩,⟨fun _ => ⟨v,head⟩,fun _ => rfl⟩⟩
    exact ⟨role,method,m,(ordered_original_tape_is_exact f _).2 m |>.mpr seat,
      rfl,a,d,at',own,meth⟩
  · rintro ⟨role,method,m,mem,yes,a,d,at',own,meth⟩
    obtain ⟨a',d',at'',_,_,head⟩ := (ordered_original_tape_is_exact f _).2 m |>.mp mem
    have eq : d' = d := by
      have e := Prod.mk.inj (Option.some.inj
        ((read_impl_iff_written_impl.mpr at'').symm.trans (read_impl_iff_written_impl.mpr at')))
      exact e.2
    subst d'
    obtain ⟨x,hd⟩ := head.mp yes
    refine ⟨role,method,m.owner,d,x,?_,own,meth,hd⟩
    simp [atStmt,projected_written_impl at']

/-- The new full tape is independent; this bridge uses the C612
authored-role theorem to recover the old chosen-role membership. -/
theorem c612_role_eligibility_agrees_on_projection {f : File2} {c : Call} {j : Nat} {r : Role} :
    (j,r) ∈ I116.eligibleRoles f.base c ↔ MarkedRole f c j r :=
  i116_eligible_role_is_exactly_a_direct_authored_role_site.trans
    c612_direct_role_is_exactly_a_positive_tape_site

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I118
