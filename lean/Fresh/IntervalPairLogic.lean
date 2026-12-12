import Fresh.IntervalPairFact

/-! Interpret the two fact constructors in an arbitrary solution. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Small

variable {cs : Constraints} {v : Labels} {ρ : Assignment} {a b : I} {z : Input}

private theorem output (p : Le v z (a.read ρ)) (aLive : HasChild a false) :
    Le v (out z) ((child false a).read ρ) := by
  have live : a.read ρ ≠ .any := by cases a <;> simp_all [HasChild,I.read]
  have h := (align_le p live).2.1
  cases a <;> first | exact h | contradiction

private theorem frozen {k} {x : Input} (fixed : v k = true) (p : Le v z (.field k x)) :
    z = .field k x := by
  have shape := (align_le p (by simp)).1
  cases z <;> simp [head] at shape
  subst_vars
  rw [field,ite_eq_left fixed] at p
  rw [p.2]

theorem holds (sat : Sat v cs ρ) : Closed v cs (Holds v ρ) := by
  constructor
  · intro f m
    rcases seed_cases m with ⟨x,y,e,rfl⟩ | ⟨x,p,rfl|rfl⟩
    · exact sat _ _ e
    · exact refl _ _
    · exact ⟨_,refl _ _,refl _ _⟩
  · intro f h t m
    cases f with
    | le a b =>
      obtain ⟨⟨x,y⟩,e,rfl⟩ := List.mem_map.mp m
      have one : Sat v [(a,b)] ρ := by simpa [Sat,Holds] using h
      exact closure one x y ((saturate_iff _ _ _).mpr (.down (.given (.head _)) e))
    | joint a b =>
      obtain ⟨z,l,r⟩ := h
      rcases List.mem_append.mp m with u | w
      · obtain ⟨p,q,rfl⟩ := descend_mem.mp u
        exact ⟨out z,output l p,output r q⟩
      · obtain ⟨k,x,y,rfl,rfl,inv,rfl⟩ := lock_mem.mp w
        have eq := (frozen inv l).symm.trans (frozen inv r)
        change Le v (.field k _) (.field k _)
        rw [eq]
        exact refl _ _
  · intro f h p q t m
    cases f <;> cases h <;> simp [combine] at m
    · obtain ⟨rfl,rfl⟩ := m
      exact trans p q
    · obtain ⟨z,l,r⟩ := q
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨z,trans l p,r⟩
      · exact ⟨z,l,trans r p⟩

def passes : Fact → Bool
  | .le .any b => decide (tag b = .any)
  | .le .. => true
  | .joint a b => decide (tag a = .any ∨ tag b = .any ∨ tag a = tag b)

theorem Holds.passes {f} (h : Holds v ρ f) : Pair.passes f = true := by
  cases f with
  | le a b =>
    cases a <;> try rfl
    apply decide_eq_true
    apply Decidable.byContradiction
    intro ne
    obtain ⟨e,r⟩ := rigid_tag ρ ne
    exact ne (e.symm.trans (align_le h r).1.symm)
  | joint a b =>
    obtain ⟨z,l,r⟩ := h
    apply decide_eq_true
    by_cases x : tag a = .any
    · exact .inl x
    by_cases y : tag b = .any
    · exact .inr (.inl y)
    obtain ⟨e,u⟩ := rigid_tag ρ x
    obtain ⟨f,w⟩ := rigid_tag ρ y
    exact .inr (.inr (((align_le l u).1.trans e).symm.trans ((align_le r w).1.trans f)))

end Fresh.Interval.Rigid.Pair
