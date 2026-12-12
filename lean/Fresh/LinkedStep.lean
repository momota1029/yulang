import Fresh.LinkedScheme

/-!
Only outgoing edges of the final SCC require imports. The same
component can be checked using those saved schemes in place of all
nested typing derivations, with its joint assumptions unchanged.
-/
namespace Fresh.BodySource.Program
open Components Deferred Fresh.Union RecBlock

def targets (r : Report) (root : Nat) :=
  ((r.graph.filter fun e => same r.graph root e.1 && !same r.graph root e.2).map
    Prod.snd).eraseDups

def imports (r : Report) (root : Nat) : Exports :=
  ⟨tabulate (targets r root) (form r)⟩

variable {p : Program} {r : Report} {root j : Nat} {s : Signature}

theorem targets_exact (h : p.resolve = some r) (root j) :
    j ∈ targets r root ↔ ¬ p.block.Inside root j ∧
      ∃ i b, (i,b) ∈ p.group ∧ p.block.Inside root i ∧ Ref p.registry p.group b j := by
  obtain ⟨a,c⟩ := (p.resolve_exact _).mp h
  simp only [targets,List.mem_eraseDups,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨i,l⟩,⟨edge,inside,out⟩,rfl⟩
    obtain ⟨b,mem,ref⟩ := (dependencies a _ _).mp edge
    have dec := c.2 i b mem l ref
    exact ⟨fun hj => Bool.eq_false_iff.mp out ((same_inside h dec).mpr hj),
      i,b,mem,(same_inside h ⟨b,mem⟩).mp inside,ref⟩
  · rintro ⟨out,i,b,mem,inside,ref⟩
    have dec := c.2 i b mem j ref
    exact ⟨(i,j),⟨(dependencies a i j).mpr ⟨b,mem,ref⟩,(same_inside h inside.1).mpr inside,
      Bool.eq_false_iff.mpr (mt (same_inside h dec).mp out)⟩,rfl⟩

theorem target_before (h : p.resolve = some r) (dec : p.block.Declared root)
    (mem : j ∈ targets r root) :
    p.block.Declared j ∧ p.rank r.graph j < p.rank r.graph root := by
  obtain ⟨out,i,b,hb,inside,ref⟩ := (targets_exact h _ _).mp mem
  exact ⟨((p.resolve_exact _).mp h).2.2 i b hb j ref,rank_lt h dec inside hb ref out⟩

theorem imports_exact (h : p.resolve = some r) (dec : p.block.Declared root) (j s) :
    (imports r root).Binds j s ↔ j ∈ targets r root ∧ (p.exports r).Binds j s := by
  rw [binds_exact]
  simp only [Exports.Binds,imports,tabulate_exact]
  constructor
  · rintro ⟨_,x,⟨mem,rfl⟩,eq⟩
    exact ⟨mem,(target_before h dec mem).1,x,eq⟩
  · rintro ⟨mem,_,x,eq⟩
    exact ⟨_,x,⟨mem,rfl⟩,eq⟩

/-- A local criterion with a finite import table. It holds for each
    joint recursive environment, before widening the exported type. -/
theorem checks_exact (h : p.resolve = some r) (dec : p.block.Declared root) (σ) :
    p.Checks root σ (imports r root).Binds ↔ ∃ n, p.Checks root σ (p.At n) := by
  constructor
  · intro ok
    refine ⟨p.rank r.graph root,?_⟩
    intro i b mem inside
    apply (ok i b mem inside).map
    rintro j ref s (localUse | ⟨out,bind⟩)
    · exact ⟨s,.inl localUse,.refl _⟩
    obtain ⟨target,full⟩ := (imports_exact h dec _ _).mp bind
    obtain ⟨d,x,rfl⟩ := (p.binds_exact _ _ _).mp full
    refine ⟨_,.inr ⟨out,?_⟩,.refl _⟩
    rw [← specialize_self]
    exact (specialize_global h j x).split h d (target_before h dec target).2
  · rintro ⟨n,ok⟩ i b mem inside
    apply (ok i b mem inside).map
    rintro j ref s (localUse | ⟨out,atS⟩)
    · exact ⟨s,.inl localUse,.refl _⟩
    have target := (targets_exact h root j).mpr ⟨out,i,b,mem,inside,ref⟩
    have inferred := (p.infer_exact _).mpr ⟨r,h,rfl⟩
    obtain ⟨z,bind,le⟩ := binding_complete inferred (i := j) (s := s) ⟨n,atS⟩
    exact ⟨z,.inr ⟨out,(imports_exact h dec _ _).mpr ⟨target,bind⟩⟩,le⟩

theorem component_exact (h : p.resolve = some r) (root s) :
    p.Instance root s ↔ p.block.Declared root ∧
      ∃ σ, σ root = s ∧ p.Checks root σ (imports r root).Binds := by
  constructor
  · rintro ⟨n,ok⟩
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      obtain ⟨dec,σ,eq,checked⟩ := ok
      exact ⟨dec,σ,eq,(checks_exact h dec σ).mpr ⟨n,checked⟩⟩
  · rintro ⟨dec,σ,eq,ok⟩
    obtain ⟨n,checked⟩ := (checks_exact h dec σ).mp ok
    exact ⟨n+1,dec,σ,eq,checked⟩

end Fresh.BodySource.Program
