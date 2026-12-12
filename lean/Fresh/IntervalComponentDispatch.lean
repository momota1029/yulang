import Fresh.IntervalComponentSource

/-!
The graph used to instantiate interval schemes has both references
of every dot, including previously hidden edges to method bodies.
The result is independent of the order of installing enabled edges.
-/
namespace Fresh.Interval.Scc.Group
open Method (Site Member Block)
open Components (Path same same_exact)

def resolveAt (g : Group) (G : Components.Graph) : Option Plan :=
  let b := g.block
  if b.canClose G then
    let state := b.round G
    g.dots.mapM fun d => (Block.unique (b.possible state d.site)).map (d,·)
  else none

def resolve (g : Group) := g.resolveAt (g.block.settle g.block.ordinary)

variable {g : Group} {plan : Plan} {G : Components.Graph}

theorem resolveAt_exact (g : Group) (G plan) :
    g.resolveAt G = some plan ↔ g.Selected g.dots plan ∧ g.block.dependencies ⊆ G := by
  cases ok : g.block.canClose G with
  | false =>
    constructor
    · simp [resolveAt,ok]
    · rintro ⟨sel,sub⟩
      rw [(Block.canClose_exact _ _).mpr ⟨sel.ready,sub⟩] at ok; contradiction
  | true =>
    have sub := ((Block.canClose_exact _ _).mp ok).2
    have fixed := Block.possible_fixed (List.Subset.trans (g.block.next_sound G) sub)
    rw [and_iff_left sub,← pickAll_exact]
    simp only [resolveAt,ok,↓reduceIte,fixed,pickAll,Block.pick]

theorem resolve_exact (g : Group) (plan) :
    g.resolve = some plan ↔ g.Selected g.dots plan := by
  have h := Block.settled (p := g.block) .start
  rw [resolve,resolveAt_exact,and_iff_left (h.1.complete h.2)]

theorem Selected.cover (sel : g.Selected g.dots plan) {s m}
    (site : s ∈ g.block.sites) (pick : g.block.Picks s m) :
    ∃ d, (d,m) ∈ plan ∧ d.site = s := by
  change s ∈ g.dots.map Dot.site at site
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp site
  rw [← sel.sites] at mem
  obtain ⟨⟨a,n⟩,e,rfl⟩ := List.mem_map.mp mem
  have eq := pick.2 _ (sel.chosen e).1
  subst n
  exact ⟨a,e,rfl⟩

theorem Selected.graph (sel : g.Selected g.dots plan) (i j) :
    (i,j) ∈ (g.program plan).graph ↔ g.block.Ref i j := by
  unfold Program.graph
  simp only [program,List.map_map,List.map_append,List.mem_append,List.mem_map,List.map_flatMap,
    List.mem_flatMap,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨c,mem,eq⟩ | ⟨⟨d,m⟩,e,eq⟩)
    · exact .inl (List.mem_map.mpr ⟨c,mem,eq⟩)
    · have site : d.site ∈ g.block.sites := by
        change d.site ∈ g.dots.map Dot.site
        rw [← sel.sites]
        exact List.mem_map.mpr ⟨d,List.mem_map.mpr ⟨_,e,rfl⟩,rfl⟩
      rcases eq with eq | eq
      · cases eq; exact .inr (.inl ⟨d.site,site,rfl,rfl⟩)
      · cases eq; exact .inr (.inr ⟨d.site,site,m,sel.chosen e,rfl,rfl⟩)
  · rintro (mem | ⟨s,site,rfl,rfl⟩ | ⟨s,site,m,pick,rfl,rfl⟩)
    · obtain ⟨c,e,eq⟩ := List.mem_map.mp mem
      exact .inl ⟨c,e,eq⟩
    · obtain ⟨m,pick⟩ := sel.ready s site
      obtain ⟨d,e,rfl⟩ := sel.cover site pick
      exact .inr ⟨(d,m),e,.inl rfl⟩
    · obtain ⟨d,e,rfl⟩ := sel.cover site pick
      exact .inr ⟨(d,m),e,.inr rfl⟩

theorem Selected.paths (sel : g.Selected g.dots plan) (i j) :
    Path (g.program plan).graph i j ↔ g.block.Walk i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | next _ edge ih => exact .next ih ((sel.graph _ _).mp edge)
  · intro h
    induction h with
    | refl => exact .refl
    | next _ edge ih => exact .next ih ((sel.graph _ _).mpr edge)

theorem components (ok : g.resolve = some plan) (i j) :
    same (g.program plan).graph i j = same (g.block.settle g.block.ordinary) i j := by
  have sel := (resolve_exact _ _).mp ok
  have h := Block.settled (p := g.block) .start
  rw [h.1.components h.2]
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,sel.paths,sel.paths,Block.component_exact sel.ready]

end Fresh.Interval.Scc.Group
