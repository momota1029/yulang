import Fresh.IntervalDemand

/-!
Ordered states agree at an invariant argument because they have a
common rigid upper. After propagation has stabilized, evaluating any
explicit subterm in the candidate agrees with building it at its root.
-/
namespace Fresh.Interval.Rigid
open Refine Small

variable {v : Labels} {g : Graph} {s t : Span} {x y : Input}

private theorem Built.forces (built : Built v g s x) (active : s.hi ≠ []) :
    Forces s (head x) := by
  cases x with
  | any => exact False.elim (active built)
  | atom => exact built
  | field | arr => exact built.1

private theorem Built.active (built : Built v g s x) (live : x ≠ .any) : s.hi ≠ [] := by
  cases x with
  | any => contradiction
  | atom => exact built.1
  | field | arr => exact built.1.1

theorem Built.mono {s t : Span} {x y : Input} (l : Built v g s x) (r : Built v g t y)
    (inc : Ordered s t) : Le v x y := by
  by_cases live : y = .any
  · subst y; simp [Le,test]
  have active := r.active live
  obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ active
  have inner := inc.2 mem
  have shape : head x = head y :=
    ((l.forces (fun e => by rw [e] at inner; contradiction)).2 u inner).symm.trans
      ((r.forces active).2 u mem)
  cases x <;> cases y <;> simp [head] at shape live
  · subst_vars; exact refl _ _
  · rename_i k a j b
    subst j
    rw [field]
    refine ⟨rfl,?_⟩
    have p := l.2
    have q := r.2
    cases h : v k <;> simp only [h,Bool.false_eq_true,↓reduceIte] at p q ⊢
    · exact Built.mono p q (step_order g inc).1
    · have left := p u inner
      have right := q u mem
      exact antisymm (Built.mono left right ⟨List.Subset.refl _,List.Subset.refl _⟩)
        (Built.mono right left ⟨List.Subset.refl _,List.Subset.refl _⟩)
  · exact (arrow _ _ _ _ _).mpr ⟨Built.mono r.2.1 l.2.1 (step_order g inc).2,
      Built.mono l.2.2 r.2.2 (step_order g inc).1⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.arr.sizeOf_spec, Input.field.sizeOf_spec] <;> omega

theorem Built.unique (l : Built v g s x) (r : Built v g s y) : x = y :=
  have inc : Ordered s s := ⟨List.Subset.refl _,List.Subset.refl _⟩
  antisymm (l.mono r inc) (r.mono l inc)

def entry (v : Labels) (g : Graph) (a : I) := walk v g [] (g.span a) (span_possible _ _)

/-- Keep the walks shared between equation collection and witness lookup. -/
structure Round where
  pending : Constraints
  candidate : Assignment

def scan (v : Labels) (g : Graph) : Round :=
  let table := g.ns.map fun a => (a,entry v g a)
  ⟨table.flatMap (fun e => e.2.extra), fun i =>
    ((table.lookup (.hole i)).map Draft.val).getD .any⟩

theorem lookup {i} (mem : I.hole i ∈ g.ns) :
    (scan v g).candidate i = (entry v g (.hole i)).val := by
  letI : ReflBEq I := (inferInstance : LawfulBEq I).toReflBEq
  unfold scan
  generalize g.ns = ns at mem ⊢
  induction ns with
  | nil => contradiction
  | cons a rest ih =>
    by_cases eq : I.hole i = a
    · subst a; simp
    · simp only [List.map_cons,List.lookup_cons,show (I.hole i == a) = false by simp [eq]]
      exact ih ((List.mem_cons.mp mem).resolve_left eq)

variable {ρ : Assignment} {cs : Constraints}

theorem pending_iff (v g e) : e ∈ (scan v g).pending ↔
    ∃ a ∈ g.ns, e ∈ (entry v g a).extra := by simp [scan,List.flatMap_map]

theorem pending_ok (ok : Sat v g.edges ρ) (cl : ClosedGraph g.ns g.edges) :
    Valid v g ρ (scan v g).pending := by
  intro e m
  obtain ⟨a,_,h⟩ := (pending_iff _ _ _).mp m
  exact (walk_ok ok cl (root ok a) (span_possible _ _) [] (by simp)).1 e h

theorem stable_entry (ok : Sat v g.edges ρ) (cl : ClosedGraph g.ns g.edges)
    (stable : (scan v g).pending ⊆ g.edges) {a} (m : a ∈ g.ns) :
    Built v g (g.span a) (entry v g a).val :=
  (walk_ok ok cl (root ok a) (span_possible _ _) [] (by simp)).2
    (fun _ h => stable ((pending_iff _ _ _).mpr ⟨a,m,h⟩))

private theorem fixed_child {k a u} (inv : v k = true) (built : Built v g s y)
    (m : I.field k a ∈ s.hi) (other : u ∈ s.hi) (actual : Built v g (g.span a) x) :
    Built v g (g.span (child false u)) x := by
  have shape := (built.forces (fun e => by rw [e] at m; contradiction)).2 _ m
  cases y <;> simp [head,tag] at shape
  subst_vars
  have all := built.2
  rw [ite_eq_left inv] at all
  rw [actual.unique (all _ m)]
  exact all _ other

theorem read_built (ok : Sat v (graph cs).edges ρ)
    (stable : (scan v (graph cs)).pending ⊆ (graph cs).edges) {a : I} (m : a ∈ nodes cs) :
    Built v (graph cs) ((graph cs).span a) (a.read (scan v (graph cs)).candidate) := by
  let G := graph cs
  have cl : ClosedGraph G.ns G.edges := saturated cs
  have built {a} (h : a ∈ G.ns) := stable_entry ok cl stable h
  have self {a} (h : a ∈ G.ns) (ne : tag a ≠ .any) :=
    (span_hi G a a).mpr ⟨h,ne,cl.refl a h⟩
  have force {a} (h : a ∈ G.ns) (ne : tag a ≠ .any) : Forces (G.span a) (tag a) := by
    have mem := self h ne
    rw [← (rigid_tag ρ ne).1]
    exact (root ok a).weak.forces (fun eq => by rw [eq] at mem; contradiction)
  induction a with
  | hole i => rw [I.read,lookup m]; exact built m
  | any =>
    change (G.span .any).hi = []
    cases eq : (G.span .any).hi with
    | nil => rfl
    | cons b bs =>
      have mem : b ∈ (G.span .any).hi := by rw [eq]; simp
      exact False.elim (((root ok .any).weak.upper mem).2 rfl)
  | atom b => exact force m (by simp [tag])
  | field k a ia =>
    have sub := ia (below_node m (by simp [parts,self_part]))
    refine ⟨force m (by simp [tag]),?_⟩
    split
    · exact fun _ h => fixed_child (by assumption) (built m) (self m (by simp [tag])) h sub
    · rw [step_span (structural ok) cl m (neg := false) rfl]; exact sub
  | arr a b ia ib =>
    refine ⟨force m (by simp [tag]),?_,?_⟩
    · rw [step_span (structural ok) cl m (neg := true) trivial]
      exact ia (below_node m (by simp [parts,self_part]))
    · rw [step_span (structural ok) cl m (neg := false) trivial]
      exact ib (below_node m (by simp [parts,self_part]))

theorem model (sat : Sat v cs ρ)
    (stable : (scan v (graph cs)).pending ⊆ (graph cs).edges) :
    Sat v cs (scan v (graph cs)).candidate := by
  have ok : Sat v (graph cs).edges ρ := closure sat
  intro a b mem
  obtain ⟨ma,mb⟩ := endpoints mem
  exact (read_built ok stable ma).mono (read_built ok stable mb)
    (span_order (g := graph cs) (saturated cs) (kept cs mem))

end Fresh.Interval.Rigid
