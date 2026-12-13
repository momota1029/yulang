import Fresh.UnionReturnImage

namespace Fresh.Interval.UnionFlow

/-- Keep the order of the input tags. If a numeric representation
    subsumes another, keep only the larger one. -/
def canonical (ks : List Base) := ks.filter fun a => decide ((castTo ks).tag a = a)

theorem canonical_exact (ks : List Base) (a : Base) :
    UnionFlow.admitted (canonical ks) a ↔ UnionFlow.admitted ks a := by
  constructor
  · simp only [UnionFlow.admitted,List.any_eq_true,canonical,List.mem_filter]
    exact fun ⟨b,⟨m,_⟩,le⟩ => ⟨b,m,le⟩
  · intro h
    rw [UnionFlow.admitted,List.any_eq_true]
    refine ⟨(castTo ks).tag a,List.mem_filter.mpr ⟨(cast_exact ..).mp h,?_⟩,?_⟩
    all_goals
      generalize castTo ks = c
      obtain ⟨r,q⟩ := c
      cases r <;> cases q <;> cases a <;> rfl

namespace Returns

def Lower (r : Row) := ∀ j a b, Base.below a b → r j b → r j a

/-- The external row is the least downward-closed row covering all
    representation tags of each monomorphic entry. -/
def Entry.publicRow (e : Entry) : Row := fun j a =>
  ∃ ks, (j,ks) ∈ e.outputs ∧ UnionFlow.admitted (canonical ks) a

theorem Entry.closed (e : Entry) : Lower e.publicRow := by
  intro j a b ab
  simp only [publicRow,UnionFlow.admitted,List.any_eq_true]
  exact fun ⟨ks,h,c,m,bc⟩ => ⟨ks,h,c,m,Base.trans ab bc⟩

theorem Entry.external {r : Row} (e : Entry) (k) (h : Lower r) :
    e.Offers k r ↔ e.kind = k ∧ ∀ j, Sub (e.publicRow j) (r j) := by
  simp only [Offers,Sub,publicRow,canonical_exact]
  simp only [UnionFlow.admitted,List.any_eq_true]
  constructor
  · exact fun ⟨eq,u⟩ => ⟨eq,fun j a ⟨ks,m,b,n,le⟩ => h j a b le (u j b ⟨ks,m,n⟩)⟩
  · exact fun ⟨eq,u⟩ => ⟨eq,fun j a ⟨ks,m,n⟩ => u j a ⟨ks,m,a,n,Base.refl _⟩⟩

end Returns
end Fresh.Interval.UnionFlow
