import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574

/-! The lexical part of a tape is addressed by an original statement and
a source link site, not by a typed slot or a registry ordinal. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

def linksTo (t : Tape) (i : Nat) (site : LinkSite) : List Nat :=
  (t.links.filter (fun a => decide (a.owner = i ∧ a.site = site))).map (·.target)

theorem target_in_lexical_fiber_iff {t : Tape} {i j : Nat} {site : LinkSite} :
    j ∈ linksTo t i site ↔ (⟨i,site,j⟩ : Link) ∈ t.links := by
  unfold linksTo
  constructor
  · rintro h
    obtain ⟨⟨o,s,k⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨hit,check⟩ := List.mem_filter.mp mem
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true check
    exact hit
  · intro h
    exact List.mem_map.mpr ⟨⟨i,site,j⟩,List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem every_fiber_has_exact_written_targets {f : File} {t : Tape} {q : Nat} {c : Call}
    (ex : ExactTape f q c t) (i j : Nat) (site : LinkSite) :
    j ∈ linksTo t i site ↔ OriginalLink f ⟨i,site,j⟩ :=
  target_in_lexical_fiber_iff.trans (ex.allLinks _)

theorem original_call_at_unique {f : File} {q : Nat} {a b : Call}
    (ha : CallAt f q a) (hb : CallAt f q b) : a = b :=
  Statement.invocation.inj (Option.some.inj (ha.symm.trans hb))

theorem original_impl_at_unique {f : File} {q : Nat} {a b : Impl}
    (ha : ImplAt f q a) (hb : ImplAt f q b) : a = b :=
  Statement.implementation.inj (Option.some.inj (ha.symm.trans hb))

theorem original_rec_at_unique {f : File} {q : Nat} {a b : RecBinder}
    (ha : RecAt f q a) (hb : RecAt f q b) : a = b :=
  Statement.recursive.inj (Option.some.inj (ha.symm.trans hb))

theorem registry_lookup_reads_actual_impl {f : File} {i j : Nat} {d : Impl}
    (atRow : LookupImpl f i j d) : ImplAt f j d := by
  obtain ⟨s,atS,tag⟩ := Emit574.registry_entry_source atRow
  simp [ImplAt,atStmt,atS,tag]

theorem call_method_fiber_iff {f : File} {t : Tape} {q j : Nat} {c : Call}
    (tape : ExactTape f q c t) (ca : CallAt f q c) :
    j ∈ linksTo t q .methodRole ↔ ∃ n, RoleAt f j n c.method := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨d,n,loc,role⟩
    have same := original_call_at_unique loc ca
    subst d
    exact ⟨n,role⟩
  · rintro ⟨n,role⟩
    exact ⟨c,n,ca,role⟩

theorem call_receiver_fiber_iff {f : File} {t : Tape} {q j : Nat} {c : Call}
    (tape : ExactTape f q c t) (ca : CallAt f q c) :
    j ∈ linksTo t q .receiverSource ↔
      SourceItem f c.item.value (.inl j) ∨ (SourceItem f c.item.value (.inr j) ∧ j < q) := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨d,loc,src⟩
    have same := original_call_at_unique loc ca
    subst d
    exact src
  · exact fun src => ⟨c,ca,src⟩

theorem impl_role_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : Impl}
    (tape : ExactTape f q c t) (src : ImplAt f i d) :
    j ∈ linksTo t i .implRole ↔ RoleAt f j d.roleName d.method := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,loc,role⟩
    have same := original_impl_at_unique loc src
    subst e
    exact role
  · exact fun role => ⟨d,src,role⟩

theorem rigid_head_fiber_iff {f : File} {t : Tape} {q i j : Nat} {c : Call} {d : Impl}
    (tape : ExactTape f q c t) (src : ImplAt f i d) :
    j ∈ linksTo t i .rigidHead ↔ ∃ n, d.head = .named n ∧ DeclTypeAt f j n := by
  rw [every_fiber_has_exact_written_targets tape]
  constructor
  · rintro ⟨e,n,loc,shape,auth⟩
    have same := original_impl_at_unique loc src
    subst e
    exact ⟨n,shape,auth⟩
  · rintro ⟨n,shape,auth⟩
    exact ⟨d,n,src,shape,auth⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
