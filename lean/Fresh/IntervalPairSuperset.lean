import Fresh.IntervalPairSubset

/-! A simultaneous walk inside the pair closure emits no new
    equations. This covers every round of the reference solver. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Memo

variable {v : Labels} {g f : Graph} {s t : Span} {d : Draft} {j : I → I → Prop}
  (h : Kernel v g j)

include h

theorem Kernel.cover (full : Full v f s d) (small : Extends f g)
    (inc : Incl s t) (ok : Valid g j t) : d.extra ⊆ g.edges := by
  induction full generalizing t with
  | leaf => exact List.nil_subset _
  | @field s k es r a eq _ ih =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons u us =>
      cases u <;> simp [view,e] at eq
      rename_i l b
      have m : I.field l b ∈ t.hi := inc.2 (by simp [e])
      cases inv : v l <;> simp [inv] at eq
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ih (small.step inc false) (h.step ok m rfl)
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        have child : b ∈ g.ns := h.parts_in (ok.high m).1 (by simp [parts,self_part])
        apply List.append_subset.mpr
        refine ⟨?_,ih (small.span b) (h.valid child)⟩
        intro edge mem
        obtain ⟨u,hit,p⟩ := List.mem_flatMap.mp mem
        have other : u ∈ t.hi := inc.2 (by rw [e]; exact .tail _ hit)
        have shape := h.high_shape ok m other
        cases u <;> simp [tag] at shape
        subst_vars
        simp only [List.mem_cons,List.not_mem_nil,or_false] at p
        rcases p with rfl|rfl
        · exact h.fixed inv (ok.meet m other)
        · exact h.fixed inv (ok.meet other m)
  | @arr s r u a b eq left right ia ib =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons z zs =>
      cases z <;> simp [view,e] at eq
      · split at eq <;> contradiction
      obtain ⟨rfl,rfl⟩ := eq
      rename_i x y
      have m : I.arr x y ∈ t.hi := inc.2 (by simp [e])
      exact List.append_subset.mpr
        ⟨ia (small.step inc true) (h.step ok m trivial),
         ib (small.step inc false) (h.step ok m trivial)⟩

theorem Kernel.close {cs} (ns : nodes cs ⊆ g.ns) (src : cs ⊆ g.edges) :
    Extends (graph cs) g := by
  refine ⟨ns,?_⟩
  rintro ⟨x,y⟩ e
  exact ((saturate_iff _ _ _).mp e).least
    ⟨fun a m => h.cl.refl a (ns m),h.cl.trans,h.cl.down⟩ src

theorem Kernel.rounds {cs} {ρ} (sat : Sat v cs ρ)
    (smaller : Extends (graph cs) g) (ns : List I) :
    Extends (graph (Rigid.run v ns cs).problem) g := by
  rw [Rigid.run]
  split
  · exact smaller
  · have prev : cs ⊆ g.edges := List.Subset.trans (kept cs) smaller.edges
    have pending : (Rigid.scan v (graph cs)).pending ⊆ g.edges := by
      intro e m
      obtain ⟨a,mem,p⟩ := (pending_iff _ _ _).mp m
      exact h.cover (Memo.complete (g := graph cs) (a := a) (closure sat))
        smaller (smaller.span a) (h.valid (smaller.nodes mem)) p
    have valid := pending_ok (g := graph cs) (closure sat) (saturated cs)
    refine Kernel.rounds (ρ := ρ) ?_ (h.close ?_ ?_) _
    · intro x y m
      rcases List.mem_append.mp m with l|r
      · exact (valid _ (List.mem_filter.mp l).1).2.2
      · exact sat _ _ r
    · apply Policy.nodes_append _ smaller.nodes
      intro x m
      rw [nodes,List.mem_eraseDups,List.mem_flatMap] at m
      obtain ⟨⟨a,b⟩,p,q⟩ := m
      obtain ⟨l,r,_⟩ := valid _ (List.mem_filter.mp p).1
      exact (List.mem_append.mp q).elim (fun m => h.parts_in (smaller.nodes l) m)
        (fun m => h.parts_in (smaller.nodes r) m)
    · exact List.append_subset.mpr ⟨fun _ p => pending (List.mem_filter.mp p).1,prev⟩
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

end Fresh.Interval.Rigid.Pair
