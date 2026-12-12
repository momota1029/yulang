import Fresh.IntervalMethodExport

/-!
Relate the executable SCCs to paths of actual references. Extra entry
edges from clients cannot merge a closed dependency region unless
some new reference also leaves the region.
-/
namespace Fresh.Interval.Method.Block
open Components (Path same same_exact)

inductive Walk (p : Block) (i : Nat) : Nat → Prop where
  | refl : Walk p i i
  | next : Walk p i j → p.Ref j k → Walk p i k

variable {p : Block} {G H : Components.Graph} {b : Binding} {x : Export}

theorem paths (ok : p.Ready) (i j) :
    Path p.dependencies i j ↔ p.Walk i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | next _ e ih => exact .next ih ((dependencies_exact ok _ _).mp e)
  · intro h
    induction h with
    | refl => exact .refl
    | next _ e ih => exact .next ih ((dependencies_exact ok _ _).mpr e)

theorem component_exact (ok : p.Ready) (i j) :
    same p.dependencies i j = true ↔ p.Walk i j ∧ p.Walk j i := by
  rw [same_exact,paths ok,paths ok]

theorem installed (h : p.exportAt G b = some x) {s m} (mem : (s,m) ∈ x.plan) :
    (s.caller,s.recv) ∈ G ∧ (s.caller,m.target) ∈ G := by
  obtain ⟨ok,sub⟩ := export_ready h
  obtain ⟨site,pick⟩ := ((export_data h).1 _ _).mp mem
  exact ⟨sub ((dependencies_exact ok _ _).mpr (.inr (.inl ⟨s,site,rfl,rfl⟩))),
    sub ((dependencies_exact ok _ _).mpr (.inr (.inr ⟨s,site,m,pick,rfl,rfl⟩)))⟩

theorem waiting {s m} (ok : p.Ready) (site : s ∈ p.sites) (pick : p.Picks s m)
    (missing : (s.caller,m.target) ∉ G) (b) : p.exportAt G b = none := by
  cases h : p.exportAt G b with
  | none => rfl
  | some x =>
    have ref : p.Ref s.caller m.target := .inr (.inr ⟨s,site,m,pick,rfl,rfl⟩)
    exact False.elim (missing ((export_ready h).2 ((dependencies_exact ok _ _).mpr ref)))

/-- The selected target can be mutually recursive with the caller
    even when neither had a direct call to the other. -/
theorem method_cycle (h : p.infer b = some x) {s m} (mem : (s,m) ∈ x.plan) :
    same p.dependencies s.caller m.target = true ↔ p.Walk m.target s.caller := by
  have ok := (export_ready h).1
  have fwd : p.Walk s.caller m.target :=
    (paths ok _ _).mp (.next .refl (installed h mem).2)
  exact (component_exact ok _ _).trans (and_iff_right fwd)

/-- An installed graph can also contain references from surrounding
    groups. It must account for all possible new outgoing edges from
    the region of interest, including those induced by methods. -/
theorem component_fixed (h : p.exportAt G b = some x) (grow : G ⊆ H)
    (locality : ∀ i j, Path G b.root i → (i,j) ∈ H →
      (i,j) ∈ G ∨ p.Ref i j) (j) :
    same H b.root j = same G b.root j := by
  obtain ⟨ok,sub⟩ := export_ready h
  have lift {i k} (fromRoot : Path G b.root i) (path : Path H i k) : Path G i k := by
    induction path with
    | refl => exact .refl
    | next _ edge ih =>
      exact .next ih ((locality _ _ (fromRoot.trans ih) edge).elim id
        (fun ref => sub ((dependencies_exact ok _ _).mpr ref)))
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  exact ⟨fun ⟨a,r⟩ => ⟨lift .refl a,lift (lift .refl a) r⟩,
    fun ⟨a,r⟩ => ⟨a.mono grow,r.mono grow⟩⟩

end Fresh.Interval.Method.Block
