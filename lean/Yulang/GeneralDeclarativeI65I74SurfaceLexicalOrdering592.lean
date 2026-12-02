import Yulang.GeneralDeclarativeI65I74SurfaceLexicalFibers592

/-! The address fibers keep exact ordered lists. A singleton
target claim is not merely membership, and cannot hide duplicates. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

theorem lexical_targets_are_strictly_ordered {f : File} {t : Tape} {q : Nat} {c : Call}
    (tape : ExactTape f q c t) (i : Nat) (s : LinkSite) :
    (linksTo t i s).Pairwise (· < ·) := by
  let keep := fun a : Link => decide (a.owner = i ∧ a.site = s)
  have hp := tape.linkOrder.filter keep
  change ((t.links.filter keep).map Link.target).Pairwise (· < ·)
  apply List.pairwise_map.mpr
  apply hp.imp_of_mem
  intro a b ha hb h
  obtain ⟨oa,sa⟩ := of_decide_eq_true (List.mem_filter.mp ha).2
  obtain ⟨ob,sb⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
  unfold Link.before Link.address at h
  rw [oa,ob,sa,sb] at h
  rcases h with bad | ⟨_,good⟩
  · omega
  · exact good

theorem strictly_ordered_list_is_singleton {xs : List Nat} {u : Nat}
    (sort : xs.Pairwise (· < ·)) (only : ∀ x, x ∈ xs ↔ x = u) : xs = [u] := by
  have existsU := (only u).mpr rfl
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have eq := (only a).mp (by simp)
    subst a
    cases rest with
    | nil => rfl
    | cons b tail =>
      have same := (only b).mp (by simp)
      subst b
      have bad := (List.pairwise_cons.mp sort).1 u (by simp)
      omega

theorem lexical_fiber_is_singleton {f : File} {t : Tape} {q i j : Nat} {c : Call} {s : LinkSite}
    (tape : ExactTape f q c t) (only : ∀ k, OriginalLink f ⟨i,s,k⟩ ↔ k = j) :
    linksTo t i s = [j] :=
  strictly_ordered_list_is_singleton (lexical_targets_are_strictly_ordered tape i s)
    (fun k => (every_fiber_has_exact_written_targets tape i k s).trans (only k))

theorem lexical_fiber_is_empty {f : File} {t : Tape} {q i : Nat} {c : Call} {s : LinkSite}
    (tape : ExactTape f q c t) (absent : ∀ k, ¬ OriginalLink f ⟨i,s,k⟩) :
    linksTo t i s = [] := by
  cases h : linksTo t i s with
  | nil => rfl
  | cons k tail =>
    have mem : k ∈ linksTo t i s := by simp [h]
    exact False.elim (absent k ((every_fiber_has_exact_written_targets tape i k s).mp mem))

theorem where_role_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : Impl}
    (tape : ExactTape f q c t) (src : ImplAt f i d) :
    j ∈ linksTo t i .whereRole ↔ ∃ cl, d.prereq = some cl ∧ DeclRoleAt f j cl.value.roleName := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,cl,loc,auth,decl⟩
    have same := original_impl_at_unique loc src
    subst e
    exact ⟨cl,auth,decl⟩
  · rintro ⟨cl,auth,decl⟩
    exact ⟨d,cl,src,auth,decl⟩

theorem where_binder_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : Impl}
    (tape : ExactTape f q c t) (src : ImplAt f i d) :
    j ∈ linksTo t i .whereBinder ↔
      ∃ cl, d.prereq = some cl ∧ d.head = .list cl.value.binder ∧ j = i := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,cl,loc,auth,shape,sameTarget⟩
    have same := original_impl_at_unique loc src
    subst e
    exact ⟨cl,auth,shape,sameTarget⟩
  · rintro ⟨cl,auth,shape,sameTarget⟩
    exact ⟨d,cl,src,auth,shape,sameTarget⟩

theorem where_free_impl_has_no_where_link_at_either_site {f : File} {t : Tape}
    {q i : Nat} {c : Call} {d : Impl}
    (tape : ExactTape f q c t) (src : ImplAt f i d) (none : d.prereq = .none) :
    linksTo t i .whereRole = [] ∧ linksTo t i .whereBinder = [] := by
  constructor <;> apply lexical_fiber_is_empty tape
  · rintro j ⟨e,cl,atE,has,_⟩
    have same := original_impl_at_unique atE src
    subst e
    rw [none] at has
    contradiction
  · rintro j ⟨e,cl,atE,has,_⟩
    have same := original_impl_at_unique atE src
    subst e
    rw [none] at has
    contradiction

theorem self_callee_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : RecBinder}
    (tape : ExactTape f q c t) (src : RecAt f i d) :
    j ∈ linksTo t i .selfCallee ↔ d.callee = d.name ∧ j = i := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,loc,auth,shape⟩
    have same := original_rec_at_unique loc src
    subst e
    exact ⟨auth,shape⟩
  · rintro ⟨auth,shape⟩
    exact ⟨d,src,auth,shape⟩

theorem self_argument_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : RecBinder}
    (tape : ExactTape f q c t) (src : RecAt f i d) :
    j ∈ linksTo t i .selfArgument ↔ d.argument = d.param ∧ j = i := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,loc,auth,shape⟩
    have same := original_rec_at_unique loc src
    subst e
    exact ⟨auth,shape⟩
  · rintro ⟨auth,shape⟩
    exact ⟨d,src,auth,shape⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
