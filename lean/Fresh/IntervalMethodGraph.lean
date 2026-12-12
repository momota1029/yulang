import Fresh.IntervalMethodModel

/-!
During a round the return of a method may propagate only if the
corresponding dependency has been installed. Merely finding a name is
insufficient for closing the group.
-/
namespace Fresh.Interval.Method.Block
open Components (Path same)

def ordinary (p : Block) : Components.Graph :=
  p.copies ++ p.sites.map fun s => (s.caller,s.recv)

def links (plan : Plan) : Components.Graph :=
  plan.map fun (s,m) => (s.caller,m.target)

def dependencies (p : Block) := p.ordinary ++ links (p.routes p.discover)

def Ref (p : Block) (i j : Nat) :=
  (i,j) ∈ p.copies ∨ (∃ s ∈ p.sites, i = s.caller ∧ j = s.recv) ∨
    ∃ s ∈ p.sites, ∃ m, p.Picks s m ∧ i = s.caller ∧ j = m.target

variable {p : Block} {G H : Components.Graph} {a b : Constraints}

theorem dependencies_exact (ok : p.Ready) (i j) : (i,j) ∈ p.dependencies ↔ p.Ref i j := by
  simp only [dependencies,ordinary,links,List.mem_append,List.mem_map,Prod.mk.injEq,Ref,or_assoc]
  apply or_congr_right
  apply or_congr
  · exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm
  · constructor
    · rintro ⟨⟨s,m⟩,mem,eq⟩
      obtain ⟨site,pick⟩ := (resolved ok _ _).mp mem
      exact ⟨s,site,m,pick,eq.1.symm,eq.2.symm⟩
    · rintro ⟨s,site,m,pick,rfl,rfl⟩
      exact ⟨(s,m),(resolved ok _ _).mpr ⟨site,pick⟩,rfl,rfl⟩

def gated (p : Block) (G : Components.Graph) (g : Constraints) :=
  agreements p.variance g ++ p.sites.flatMap fun s =>
    (p.possible g s).flatMap fun m =>
      if (s.caller,m.target) ∈ G then p.edges s m else []

theorem gated_exact (p : Block) (G g e) : e ∈ p.gated G g ↔
    e ∈ agreements p.variance g ∨ ∃ s ∈ p.sites, ∃ m ∈ p.possible g s,
      (s.caller,m.target) ∈ G ∧ e ∈ p.edges s m := by
  simp [gated]

theorem gated_sub (p : Block) (G g) : p.gated G g ⊆ p.emit g := by
  intro e mem
  rcases (gated_exact _ _ _ _).mp mem with h | ⟨s,ms,m,mm,_,h⟩
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s,ms,List.mem_flatMap.mpr ⟨m,mm,h⟩⟩)

theorem gated_mono (p : Block) (inc : G ⊆ H) (sub : a ⊆ b) : p.gated G a ⊆ p.gated H b := by
  rintro ⟨x,y⟩ mem
  apply (gated_exact _ _ _ _).mpr
  rcases (gated_exact _ _ _ _).mp mem with h | ⟨s,ms,m,mm,edge,e⟩
  · obtain ⟨u,k,l,r,ex,ey,h,i,j⟩ := (agreements_exact _ _ _ _).mp h
    exact .inl ((agreements_exact _ _ _ _).mpr ⟨u,k,l,r,ex,ey,h,sub i,sub j⟩)
  · obtain ⟨decl,key,u,l⟩ := (possible_exact _ _ _ _).mp mm
    exact .inr ⟨s,ms,m,(possible_exact _ _ _ _).mpr ⟨decl,key,u,sub l⟩,inc edge,e⟩

def restricted (p : Block) (G : Components.Graph) : Policy.Rules :=
  ⟨p.pool,p.gated G,p.gated_mono (List.Subset.refl _),fun sub =>
    List.Subset.trans (Policy.nodes_mono (p.gated_sub G _)) (p.emit_bounded sub)⟩

def round (p : Block) (G : Components.Graph) := Policy.run (p.restricted G) p.seed

def nextEdges (p : Block) (G : Components.Graph) := links (p.routes (p.round G))

theorem round_sound (p : Block) (G) : p.round G ⊆ p.discover := by
  obtain ⟨base,cl,done⟩ := Policy.fixed p.rules (cs := p.seed) (fun _ h => List.mem_append_left _ h)
  exact Policy.least _ cl (List.Subset.trans (p.gated_sub G _) done) base

theorem round_mono (p : Block) (inc : G ⊆ H) : p.round G ⊆ p.round H := by
  obtain ⟨base,cl,done⟩ := Policy.fixed (p.restricted H) (cs := p.seed)
    (fun _ h => List.mem_append_left _ h)
  exact Policy.least _ cl (List.Subset.trans (p.gated_mono inc (List.Subset.refl _)) done) base

theorem round_complete (installed : p.nextEdges G ⊆ G) : p.discover ⊆ p.round G := by
  obtain ⟨base,cl,done⟩ := Policy.fixed (p.restricted G) (cs := p.seed)
    (fun _ h => List.mem_append_left _ h)
  refine least ⟨base,cl,?_,?_⟩
  · intro x k a b inv l r
    exact done ((gated_exact _ _ _ _).mpr (.inl ((agreements_exact _ _ _ _).mpr
      ⟨x,k,a,b,rfl,rfl,inv,l,r⟩)))
  · intro s ms m decl key lo e h
    have mm := (possible_exact _ _ _ _).mpr ⟨decl,key,lo⟩
    have mem : (s,m) ∈ p.routes (p.round G) :=
      List.mem_flatMap.mpr ⟨s,ms,List.mem_map.mpr ⟨m,mm,rfl⟩⟩
    have edge := installed (List.mem_map.mpr ⟨(s,m),mem,rfl⟩)
    exact done ((gated_exact _ _ _ _).mpr (.inr ⟨s,ms,m,mm,edge,h⟩))

theorem possible_fixed (installed : p.nextEdges G ⊆ G) (s) :
    p.possible (p.round G) s = p.possible p.discover s := by
  unfold possible
  congr 1
  apply List.filter_congr
  intro m _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,sees_exact]
  exact and_congr_right fun _ =>
    ⟨fun ⟨x,l⟩ => ⟨x,p.round_sound G l⟩,fun ⟨x,l⟩ => ⟨x,round_complete installed l⟩⟩

theorem routes_fixed (installed : p.nextEdges G ⊆ G) :
    p.routes (p.round G) = p.routes p.discover := by
  simp only [routes,possible_fixed installed]

theorem next_sound (p : Block) (G) : p.nextEdges G ⊆ p.dependencies := by
  intro e h
  obtain ⟨⟨s,m⟩,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨t,site,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨n,mm,eq⟩ := List.mem_map.mp h
  cases eq
  obtain ⟨decl,key,u,lo⟩ := (possible_exact _ _ _ _).mp mm
  have cand := (candidates_exact _ _ _).mp
    ((possible_exact _ _ _ _).mpr ⟨decl,key,u,p.round_sound G lo⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,(route_exact _ _ _).mpr ⟨site,cand⟩,rfl⟩)

def canClose (p : Block) (G : Components.Graph) : Bool :=
  let g := p.round G
  let plan := p.routes g
  decide (p.ordinary ⊆ G) && decide (links plan ⊆ G) && p.ready g

theorem canClose_exact (p : Block) (G) :
    p.canClose G = true ↔ p.Ready ∧ p.dependencies ⊆ G := by
  simp only [canClose,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨base,h⟩,ok⟩
    have installed : p.nextEdges G ⊆ G := h
    have eq := routes_fixed installed
    rw [eq] at h
    simp only [ready,possible_fixed installed] at ok
    exact ⟨(ready_exact _).mp ok,fun _ m => (List.mem_append.mp m).elim (fun l => base l)
      (fun r => h r)⟩
  · rintro ⟨ok,sub⟩
    have installed := List.Subset.trans (p.next_sound G) sub
    refine ⟨⟨fun _ h => sub (List.mem_append_left _ h),installed⟩,?_⟩
    simp only [ready,possible_fixed installed]
    exact (ready_exact _).mpr ok

theorem stays_ready (ok : p.canClose G = true) (inc : G ⊆ H) : p.canClose H = true := by
  obtain ⟨ready,sub⟩ := (canClose_exact _ _).mp ok
  exact (canClose_exact _ _).mpr ⟨ready,List.Subset.trans sub inc⟩

end Fresh.Interval.Method.Block
