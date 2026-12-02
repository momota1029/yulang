import Yulang.GeneralDeclarativeI65I74SurfaceS2Goal575

/-! Consequences of the fixed S2 output relation. No claim that a
general prefix producer exists is made here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2

theorem one_written_recursive_receipt_per_owner {f : File} {e z : RecTyping}
    (he : WrittenRec f e) (hz : WrittenRec f z) (owner : e.owner = z.owner) :
    e = z := by
  obtain ⟨er,r,loc,rd,param,ann,_,_,arg,ret,rhs,_,fld⟩ := he
  obtain ⟨zs,t,loc',rd',param',ann',_,_,arg',ret',rhs',_,fld'⟩ := hz
  rw [← owner] at loc'
  have s := Option.some.inj (loc.symm.trans loc')
  subst zs
  have v : r = t := Statement.recursive.inj (rd.symm.trans rd')
  subst t
  have a : e.param = z.param := param.trans param'.symm
  have b : e.annotation = z.annotation := ann.trans ann'.symm
  have c : e.argument = z.argument := arg.trans arg'.symm
  have d : e.returnedSlot = z.returnedSlot := ret.trans (by rw [owner,ret'])
  have g : e.rhsSlot = z.rhsSlot := rhs.trans (by rw [owner,rhs'])
  have k : e.fieldKey = z.fieldKey := fld.trans fld'.symm
  cases e; cases z; congr

/-- There is no raw direction from the recursive return binder back to
the record RHS. This does not speak about a solver's derived paths. -/
theorem no_direct_reverse_recursive_rhs_in_original_rules (f : File) (q : Nat) (c : Call)
    (i : Nat) : ¬ SourceInterval f q c (returned i,rhsType i) := by
  intro h
  rcases h with ⟨j,r,found,e⟩ | ⟨j,found,sides⟩
  · have first := congrArg Prod.fst e
    change returned i = rhsType j at first
    simp only [returned,rhsType] at first
    omega
  · rcases sides with e | e
    · have second := congrArg Prod.snd e
      change rhsType i = itemType q at second
      simp only [rhsType,itemType] at second
      omega
    · have first := congrArg Prod.fst e
      change returned i = itemType q at first
      simp only [returned,itemType] at first
      omega

theorem every_exact_prefix_has_the_forward_but_not_the_reverse_rhs
    {f : File} {q i : Nat} {c : Call} {r : RecBinder} {t : Tape} {p : TypedPrefix}
    (ok : ExactPrefix f q c t p) (written : RecAt f i r) :
    (rhsType i,returned i) ∈ p.intervals ∧ (returned i,rhsType i) ∉ p.intervals := by
  refine ⟨(ok.allIntervals _).2 (Or.inl ⟨i,r,written,rfl⟩),?_⟩
  intro h
  exact no_direct_reverse_recursive_rhs_in_original_rules _ _ _ _ ((ok.allIntervals _).1 h)

theorem the_actual_item_has_two_return_alias_edges {f : File} {q i : Nat} {c : Call}
    {t : Tape} {p : TypedPrefix} (ok : ExactPrefix f q c t p)
    (item : SourceItem f c.item.value (.inr i)) :
    (returned i,itemType q) ∈ p.intervals ∧ (itemType q,returned i) ∈ p.intervals :=
  ⟨(ok.allIntervals _).2 (Or.inr ⟨i,item,Or.inl rfl⟩),
    (ok.allIntervals _).2 (Or.inr ⟨i,item,Or.inr rfl⟩)⟩

theorem no_unique_written_role_means_no_typed_root_role
    {f : File} {q : Nat} {c : Call} {k : CallTyping}
    (ok : ExactCallTyping f q c k) :
    k.rootRole = none ↔ ¬ ∃ i n, RootRole f c i n := by
  constructor
  · rintro none ⟨i,n,actual⟩
    have v := (ok.uniqueRootRole i n).2 actual
    rw [none] at v
    contradiction
  · intro no
    cases h : k.rootRole with
    | none => rfl
    | some pair =>
      obtain ⟨i,n⟩ := pair
      exact (no ⟨i,n,(ok.uniqueRootRole i n).1 h⟩).elim

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2
