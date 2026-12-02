import Yulang.GeneralDeclarativeI65I74SurfaceTypedLexicalEntry592
import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578

/-! An original role owner is unique by the scoped written-name rule,
not because the checker chose only one candidate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open S2 S2.S3

theorem written_impl_role_is_the_only_target {f : File} {q i j : Nat} {c : Call} {d : Impl} {t : Tape}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (src : ImplAt f i d)
    (role : RoleAt f j d.roleName d.method) : linksTo t i .implRole = [j] := by
  apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .implRole)
  intro k
  rw [impl_role_fiber_iff tape src]
  exact ⟨fun loc => Shell578.original_role_owner_unique sc ⟨d.method,loc⟩ ⟨d.method,role⟩,
    fun eq => eq.symm ▸ role⟩

theorem written_where_role_is_the_only_target
    {f : File} {q i j : Nat} {c : Call} {d : Impl} {cl : Located Clause} {t : Tape}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (src : ImplAt f i d)
    (req : d.prereq = some cl) (role : DeclRoleAt f j cl.value.roleName) :
    linksTo t i .whereRole = [j] := by
  apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .whereRole)
  intro k
  rw [where_role_fiber_iff tape src]
  constructor
  · rintro ⟨cl',exact,decl⟩
    have eq := Option.some.inj (exact.symm.trans req)
    subst cl'
    exact Shell578.original_role_owner_unique sc decl role
  · intro eq
    exact ⟨cl,req,eq.symm ▸ role⟩

theorem actual_where_binds_at_its_own_impl_owner
    {f : File} {q i : Nat} {c : Call} {d : Impl} {cl : Located Clause} {t : Tape}
    (tape : ExactTape f q c t) (src : ImplAt f i d)
    (req : d.prereq = some cl) (head : d.head = .list cl.value.binder) :
    linksTo t i .whereBinder = [i] := by
  apply strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i .whereBinder)
  intro k
  rw [where_binder_fiber_iff tape src]
  exact ⟨fun ⟨_,_,_,eq⟩ => eq,fun eq => ⟨cl,req,head,eq⟩⟩

theorem selected_impl_uses_the_call_roles_original_declaration
    {f : File} {q i j ord : Nat} {c : Call} {d : Impl} {t : Tape} {name : String}
    (sc : SyntaxScope f) (tape : ExactTape f q c t) (lookup : LookupImpl f ord i d)
    (sameName : d.roleName = name) (role : RoleAt f j name c.method) :
    linksTo t i .implRole = [j] := by
  obtain ⟨owner,loc⟩ := Registry578.role_owner_of_binds sc lookup
  have declared := Registry578.role_owner_sound loc
  have forName : DeclRoleAt f owner name := ⟨d.method,sameName ▸ declared⟩
  have same := Shell578.original_role_owner_unique sc forName ⟨c.method,role⟩
  subst owner
  exact written_impl_role_is_the_only_target sc tape (registry_lookup_reads_actual_impl lookup) declared

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
