import Fresh.IntervalOnlineRun

/-!
The order of a plan is the order of discovery. Its multiset of sites
is exactly the original one, including repeated occurrences.
-/
namespace Fresh.Interval.Scc.Online
open Method (Member)

variable {g : Group} {acc final : Plan} {todo : List Dot} {d : Dot} {m : Member}

theorem Resolves.closed (steps : Resolves g acc todo final) : (stage g final).Closed := by
  induction steps with
  | done ok => exact ok
  | step _ _ _ _ ih => exact ih

theorem Resolves.extension (steps : Resolves g acc todo final) :
    ∃ more, final = acc ++ more ∧ (more.map Prod.fst).Perm todo := by
  induction steps with
  | done => exact ⟨[],by simp,.refl _⟩
  | @step acc ds r fin _ round _ _ ih =>
    obtain ⟨tail,eq,perm⟩ := ih
    refine ⟨r.chosen ++ tail,by simp [eq],?_⟩
    rw [List.map_append]
    exact (perm.append_left _).trans round.partition

theorem Resolves.sites (steps : Resolves g [] g.dots final) :
    (final.map Prod.fst).Perm g.dots := by
  obtain ⟨more,rfl,perm⟩ := steps.extension
  exact perm

theorem Resolves.unique (steps : Resolves g acc todo final) {other}
    (h : Resolves g acc todo other) : final = other := by
  induction steps generalizing other with
  | done =>
    cases h with
    | done => rfl
    | step _ r more _ => cases r; contradiction
  | @step acc ds r fin ok round more _ ih =>
    cases h with
    | done => cases round; contradiction
    | @step _ _ r' _ _ next _ tail =>
      have ready := Program.warm_exact (a := []) (todo := ds) ok .nil (fun _ _ h => by contradiction)
      have eq := ((scan_exact ok ready _ _).mpr round).symm.trans
        ((scan_exact ok ready _ _).mpr next)
      subst r'
      exact ih tail

theorem Resolves.owner (steps : Resolves g acc todo final)
    (mem : (d,m) ∈ final) :
    (d,m) ∈ acc ∨ ∃ x, g.param m.target = .method m.owner d.site.key x := by
  induction steps with
  | done => exact .inl mem
  | step _ round _ _ ih =>
    rcases ih mem with earlier | owner
    · rcases List.mem_append.mp earlier with old | new
      · exact .inl old
      · exact .inr (round.owner new)
    · exact .inr owner

theorem Resolves.calls (steps : Resolves g [] g.dots final) (c) :
    c ∈ (stage g final).calls ↔ c ∈ (g.program final).calls := by
  have dots : (g.dots.map producer).Perm (final.map fun dm => producer dm.1) := by
    simpa only [List.map_map,Function.comp_def] using steps.sites.symm.map producer
  simp only [stage,Program.extend,Group.program,List.flatMap_nil,List.append_nil,
    List.mem_append,dots.mem_iff,or_assoc]
  apply or_congr_right
  constructor
  · rintro (left | right)
    · obtain ⟨⟨d,m⟩,e,rfl⟩ := List.mem_map.mp left
      exact List.mem_flatMap.mpr ⟨(d,m),e,List.mem_cons_self⟩
    · obtain ⟨⟨d,m⟩,e,rfl⟩ := List.mem_map.mp right
      exact List.mem_flatMap.mpr ⟨(d,m),e,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro h
    obtain ⟨⟨d,m⟩,e,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (List.mem_map.mpr ⟨(d,m),e,rfl⟩)
    · obtain rfl := List.mem_singleton.mp h
      exact .inr (List.mem_map.mpr ⟨(d,m),e,rfl⟩)

/-- No later round can merge a published component or alter the
    interval table that was read to choose a method. -/
theorem Resolves.unchanged {g : Group} {acc todo final a i}
    (steps : Resolves g acc todo final) (ready : (stage g acc).Ready todo a)
    (hit : Known a i) :
    (stage g final).members i = (stage g acc).members i ∧
    fetch a i = fetch (stage g final).schedule i := by
  have ok := steps.closed
  obtain ⟨more,rfl,perm⟩ := steps.extension
  have fresh : Program.FreshCalls a (more.map provider) := by
    intro c e
    obtain ⟨⟨d,m⟩,mem,rfl⟩ := List.mem_map.mp e
    exact ready.clean d (perm.mem_iff.mp (List.mem_map.mpr ⟨_,mem,rfl⟩))
  rw [append_stage] at ok ⊢
  exact ⟨ready.built.members_fixed hit fresh,(ready.built.extend fresh).canonical ok hit⟩

end Fresh.Interval.Scc.Online
