import Fresh.IntervalPairRows

/-! An indexed traversal starts with one task per rigid node and
    one per comparison of rigid nodes, including reflexive ones. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def Starts (g : Graph) (t : Task) :=
  t.2 ∈ g.ns ∧ tag t.2 ≠ .any ∧
  ∀ l ∈ t.1.toList, l ∈ g.ns ∧ tag l ≠ .any ∧ (l,t.2) ∈ g.edges

variable {g : Graph} {v : Labels} {j : I → I → Prop} {t u : Task}

theorem Starts.pool_mem (m : Starts g t) : t ∈ pool g := by
  obtain ⟨_|x,y⟩ := t
  · exact single.mpr m.1
  · exact both.mpr ⟨(m.2.2 x (.head _)).1,m.1⟩

theorem Valid.starts {s : Span} (ok : Valid g j s) (m : t ∈ tasks s) : Starts g t := by
  obtain ⟨lo,hi⟩ := fragments m
  exact ⟨(ok.high hi).1,(ok.high hi).2,
    fun _ p => ⟨(ok.low (lo p)).1,(ok.low (lo p)).2,ok.cross (lo p) hi⟩⟩

variable (h : Kernel v g j)
include h

theorem Kernel.starts_exact : Starts g t ↔ ∃ x ∈ g.ns, t ∈ tasks (g.span x) := by
  constructor
  · intro m
    refine ⟨t.2,m.1,?_⟩
    have hit := (span_hi g t.2 t.2).mpr ⟨m.1,m.2.1,h.cl.refl _ m.1⟩
    obtain ⟨_|x,y⟩ := t
    · exact single.mpr hit
    · exact both.mpr ⟨(span_lo _ _ _).mpr (m.2.2 x (.head _)),hit⟩
  · rintro ⟨x,p,q⟩
    exact Valid.starts (h.valid p) q

theorem Kernel.depth_exact : finiteCheck v g = true ↔
    ∀ t, Starts g t → ∃ n, Short v g n t := by
  rw [finite_iff]
  constructor
  · intro ok a p
    obtain ⟨x,m,y⟩ := h.starts_exact.mp p
    exact ok x m a y
  · exact fun ok x m a p => ok a (h.starts_exact.mpr ⟨x,m,p⟩)

theorem Kernel.next_starts (s : Starts g t) (m : u ∈ next v g t) : Starts g u := by
  have ok : Valid g j (fragment t) := by
    refine ⟨fun p => ⟨(s.2.2 _ p).1,(s.2.2 _ p).2.1⟩,?_,?_,?_⟩
    · intro x p
      rw [List.mem_singleton.mp p]
      exact ⟨s.1,s.2.1⟩
    · intro x y p q
      rw [List.mem_singleton.mp q]
      exact (s.2.2 _ p).2.2
    · intro x y p q
      rw [List.mem_singleton.mp p,List.mem_singleton.mp q]
      exact h.root s.1
  have step {neg} (e : HasChild t.2 neg)
      (hit : u ∈ tasks (g.step (fragment t) neg)) : Starts g u :=
    Valid.starts (h.step ok (.head _) e) hit
  unfold next at m
  split at m
  next k a eq =>
    split at m
    · apply Valid.starts (j := j) _ m
      apply h.valid
      apply h.parts_in s.1
      simp [eq,parts,self_part]
    next nope =>
      exact step (by simp [eq,HasChild]) m
  next x y eq =>
    exact (List.mem_append.mp m).elim
      (step (by simp [eq,HasChild]))
      (step (by simp [eq,HasChild]))
  · contradiction

theorem Kernel.rows_pool (s : Starts g t) : rows v g t ⊆ pool g := by
  have via_live (k a) (ok : ∀ x, k = some x → x ∈ g.ns) : via g k a ⊆ pool g := by
    intro r m
    obtain ⟨b,bh,rfl⟩ := List.mem_map.mp m
    have node := ((span_hi _ _ _).mp bh).1
    cases k with
    | none => exact single.mpr node
    | some x => exact both.mpr ⟨ok _ rfl,node⟩
  have pos (good : HasChild t.2 false) (x) (m : t.1.map (child false) = some x) : x ∈ g.ns := by
    obtain ⟨l,e,rfl⟩ := Option.map_eq_some_iff.mp m
    obtain ⟨mem,rig,le⟩ := s.2.2 l (by simp [e])
    have eq := h.align le mem rig s.2.1
    apply h.parts_in mem
    revert good eq
    generalize t.2 = y
    cases l <;> cases y <;> simp [HasChild,tag,parts,child,self_part]
  unfold rows
  split
  next k a eq =>
    apply via_live
    split
    · rintro x e
      cases e
      apply h.parts_in s.1
      simp [eq,parts,self_part]
    · exact pos (by simp [eq,HasChild])
  next a b eq =>
    refine List.append_subset.mpr ⟨?_,via_live _ _ (pos (by simp [eq,HasChild]))⟩
    split
    · exact List.nil_subset _
    · apply via_live
      intro x e
      cases e
      apply h.parts_in s.1
      simp [eq,parts,self_part]
  · exact List.nil_subset _

end Fresh.Interval.Rigid.Pair
