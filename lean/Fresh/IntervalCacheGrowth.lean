import Fresh.IntervalCache

/-!
A new call whose caller was never exported cannot change any cached
component. In particular, the previous table is still a legal prefix
of the build for the larger graph.
-/
namespace Fresh.Interval.Scc.Program
open Components (Path)

def extend (p : Program) (extra : List Call) : Program :=
  {p with calls := p.calls ++ extra}

def FreshCalls (a : Cache) (extra : List Call) := ∀ c ∈ extra, ¬ Known a c.caller

variable {p : Program} {a : Cache} {i j : Nat} {extra : List Call}

theorem subgraph (p : Program) (extra) : p.graph ⊆ (p.extend extra).graph := by
  simp only [graph,extend,List.map_append]
  exact fun _ m => List.mem_append_left _ m

theorem Built.path (built : p.Built a) (hit : Known a i) (fresh : FreshCalls a extra)
    (path : Path (p.extend extra).graph i j) : Path p.graph i j ∧ Known a j := by
  induction path with
  | refl => exact ⟨.refl,hit⟩
  | next _ edge ih =>
    simp only [graph,extend,List.map_append,List.mem_append] at edge
    rcases edge with old | added
    · exact ⟨ih.1.next old,built.edge ih.2 old⟩
    · obtain ⟨c,m,eq⟩ := List.mem_map.mp added
      cases eq
      exact False.elim (fresh c m ih.2)

theorem Built.members_fixed (built : p.Built a) (hit : Known a i)
    (fresh : FreshCalls a extra) : (p.extend extra).members i = p.members i := by
  unfold members
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  rw [Components.same_exact,Components.same_exact]
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨before,known⟩ := built.path hit fresh l
    exact ⟨before,(built.path known fresh r).1⟩
  · rintro ⟨l,r⟩
    exact ⟨l.mono (subgraph _ _),r.mono (subgraph _ _)⟩

private theorem same_frame (fixed : (p.extend extra).members i = p.members i)
    (skip : ∀ c ∈ extra, c.caller ∉ p.members i) (cache) :
    (p.extend extra).frame i cache = p.frame i cache := by
  have empty : extra.filter (fun c => decide (c.caller ∈ p.members i)) = [] := by
    clear fixed
    induction extra with
    | nil => rfl
    | cons c rest ih =>
      obtain ⟨out,tail⟩ := List.forall_mem_cons.mp skip
      simp [out,ih tail]
  simp only [frame,fixed,build]
  simp only [extend,List.filter_append,empty,List.append_nil]
  rfl

theorem Built.extend (built : p.Built a) (fresh : FreshCalls a extra) :
    (p.extend extra).Built a := by
  induction built with
  | nil => exact .nil
  | @push old root prior dec miss avail ih =>
    have skip (c) (m : c ∈ extra) : c.caller ∉ p.members root :=
      fun h => fresh c m ((known_cons _ _ _).mpr (.inl h))
    have next := ih (fun c m h => fresh c m ((known_cons _ _ _).mpr (.inr h)))
    have hit : Known (p.frame root old :: old) root :=
      (known_cons _ _ _).mpr (.inl (self dec))
    have fixed := (prior.push dec miss avail).members_fixed hit fresh
    have ready : (p.extend extra).Available old root := by
      unfold Available
      rw [fixed]
      intro c e src out
      rcases List.mem_append.mp e with m | m
      · exact avail c m src out
      · exact False.elim (skip c m src)
    rw [← same_frame fixed skip]
    exact .push next dec miss ready

end Fresh.Interval.Scc.Program
