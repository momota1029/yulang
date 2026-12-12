import Fresh.IntervalMemoReady

/-! Enlarging the graph can expose more rigid bounds on either side.
    It preserves membership when following both children of an arrow. -/
namespace Fresh.Interval.Rigid.Memo
open Refine

structure Extends (g h : Graph) : Prop where
  nodes : g.ns ⊆ h.ns
  edges : g.edges ⊆ h.edges

def Incl (s t : Span) := s.lo ⊆ t.lo ∧ s.hi ⊆ t.hi

variable {g h : Graph} {cs ds : Constraints} {s t : Span}

theorem covers (sub : cs ⊆ saturate ds) : Extends (graph cs) (graph ds) :=
  ⟨List.Subset.trans (Policy.nodes_mono sub) (Policy.nodes_sat _),
    Policy.least_sat (Policy.close_sat _) sub⟩

theorem Extends.span (sub : Extends g h) (a : I) : Incl (g.span a) (h.span a) := by
  simp only [Incl,List.subset_def,span_lo,span_hi]
  exact ⟨fun {_} ⟨m,r,e⟩ => ⟨sub.nodes m,r,sub.edges e⟩,
    fun {_} ⟨m,r,e⟩ => ⟨sub.nodes m,r,sub.edges e⟩⟩

theorem Extends.step (sub : Extends g h) (inc : Incl s t) (neg) :
    Incl (g.step s neg) (h.step t neg) := by
  cases neg <;> simp only [Incl,Graph.step,List.subset_def,List.mem_filter,Bool.and_eq_true,
    List.any_eq_true,decide_eq_true_eq,↓reduceIte,Bool.false_eq_true]
  · exact ⟨fun {_} ⟨m,r,a,p,e⟩ => ⟨sub.nodes m,r,a,inc.1 p,sub.edges e⟩,
      fun {_} ⟨m,r,a,p,e⟩ => ⟨sub.nodes m,r,a,inc.2 p,sub.edges e⟩⟩
  · exact ⟨fun {_} ⟨m,r,a,p,e⟩ => ⟨sub.nodes m,r,a,inc.2 p,sub.edges e⟩,
      fun {_} ⟨m,r,a,p,e⟩ => ⟨sub.nodes m,r,a,inc.1 p,sub.edges e⟩⟩

variable {v : Labels} {r : Draft}

theorem Full.covered (full : Full v g s r) (smaller : Extends g (graph ds))
    (done : Final v ds) (inside : s.hi ⊆ g.ns) (inc : Incl s t)
    (ready : Ready v (graph ds) t) : r.extra ⊆ saturate ds := by
  have step (s neg) : (g.step s neg).hi ⊆ g.ns := fun _ m => (List.mem_filter.mp m).1
  induction full generalizing t with
  | leaf => exact List.nil_subset _
  | @field s k es r a eq _ ih =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons u us =>
      cases u <;> simp [view,e] at eq
      rename_i l b
      have m : I.field l b ∈ s.hi := by simp [e]
      have here := smaller.nodes (inside m)
      cases inv : v l <;> simp [inv] at eq
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ih (step _ _) (smaller.step inc false) (ready.field_step (inc.2 m) inv)
      · obtain ⟨rfl,rfl,rfl⟩ := eq
        have child : b ∈ nodes ds := below_node here (by simp [parts,self_part])
        apply List.append_subset.mpr
        refine ⟨?_,ih (fun _ h => ((span_hi _ _ _).mp h).1) (smaller.span b) (done.root child)⟩
        intro edge mem
        obtain ⟨u,hit,choice⟩ := List.mem_flatMap.mp mem
        have pair := ready.fixed_edges (inc.2 m) here inv (saturated ds) u
          (inc.2 (by rw [e]; exact .tail _ hit))
        simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
        rcases choice with rfl | rfl
        · exact pair.2
        · exact pair.1
  | @arr s r u a b eq left right ia ib =>
    cases e : s.hi with
    | nil => simp [view,e] at eq
    | cons z zs =>
      cases z <;> simp [view,e] at eq
      · split at eq <;> contradiction
      · obtain ⟨rfl,rfl⟩ := eq
        rename_i x y
        have both := ready.arr_step (inc.2 (show I.arr x y ∈ s.hi by simp [e]))
        exact List.append_subset.mpr
          ⟨ia (step _ _) (smaller.step inc true) both.1,ib (step _ _) (smaller.step inc false) both.2⟩

theorem Final.contains (done : Final v ds) (sub : cs ⊆ saturate ds)
    {ρ} (sat : Sat v cs ρ) : (Rigid.scan v (graph cs)).pending ⊆ saturate ds := by
  intro e m
  obtain ⟨a,mem,edge⟩ := (pending_iff _ _ _).mp m
  have inc := covers sub
  exact (complete (g := graph cs) (a := a) (closure sat)).covered inc done
    (fun _ h => ((span_hi _ _ _).mp h).1) (inc.span a) (done.root (inc.nodes mem)) edge

end Fresh.Interval.Rigid.Memo
