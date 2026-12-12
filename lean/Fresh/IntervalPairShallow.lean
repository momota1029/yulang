import Fresh.IntervalPairRowGraph

/-! Scalar signatures usually have no compound bound below a
    constructor. Then every descent stops after at most one edge. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def Shallow (g : Graph) :=
  ∀ x ∈ g.ns, ∀ neg, HasChild x neg →
    ∀ a, (child neg x,a) ∈ g.edges → ¬ HasChild a false

theorem leaf {v g t} (h : ¬ HasChild t.2 false) : Short v g 1 t := by
  intro u p
  cases e : t.2 <;> simp [next,e,HasChild] at h p

theorem Shallow.short {g : Graph} {t : Task} (h : Shallow g)
    (v : Labels) (ok : Compatible g) (s : Starts g t) : Short v g 2 t := by
  intro u m
  apply leaf
  rw [← rows_exact] at m
  obtain ⟨r,p,q⟩ := List.mem_flatMap.mp m
  have eq : u.2 = r.2 := by
    rcases List.mem_cons.mp q with e|e
    · rw [e]
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
      rfl
  rw [eq]
  have via {l x neg} (mem : x ∈ g.ns) (pos : HasChild x neg)
      (hit : r ∈ Pair.via g l (child neg x)) : ¬ HasChild r.2 false := by
    obtain ⟨b,bh,rfl⟩ := List.mem_map.mp hit
    exact h x mem neg pos b ((span_hi _ _ _).mp bh).2.2
  obtain ⟨_|x,y⟩ := t <;> cases y <;> simp only [rows,List.nil_append] at p <;> try contradiction
  · exact via (neg := false) s.1 rfl p
  · exact via (neg := false) s.1 trivial p
  · exact via (neg := false) s.1 rfl p
  · rcases List.mem_append.mp p with lhs | rhs
    · have xm := s.2.2 x (.head _)
      have shape := ok xm.2.2 xm.1 xm.2.1 s.2.1
      have pos : HasChild x true := by cases x <;> simp [tag,HasChild] at shape ⊢
      exact via xm.1 pos lhs
    · exact via (neg := false) s.1 trivial rhs

theorem Kernel.shallow {v g j} (h : Kernel v g j) (s : Shallow g) :
    finiteCheck v g = true :=
  h.depth_exact.mpr fun _ p => ⟨2,s.short v h.compatible p⟩

end Fresh.Interval.Rigid.Pair
