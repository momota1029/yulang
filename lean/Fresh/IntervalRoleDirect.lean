import Fresh.IntervalRoleBindings

/-! Eliminate all generated role centers from the typing derivation. -/
namespace Fresh.Interval.Scc.Constrained.Direct

variable {g : Group} {sc : Scopes} {s : Selection} {i : Nat} {σ : Named.Env} {mode : Mode}

private theorem pair_used {r t : Guard} (mr : r ∈ s.guards) (mt : t ∈ s.guards)
    (hr : (s.program g).Inside i r.dot.site.caller)
    (ht : (s.program g).Inside i t.dot.site.caller)
    (sat : Center.Satisfies g.variance ((s.program g).bounds r.dot.site.caller) σ) :
    Center.Satisfies g.variance (r.links t) σ := by
  intro c m
  have same := Program.same_members ((Program.members_exact _ _ _).mpr hr)
  have mem : t.dot.site.caller ∈ (s.raw g).members r.dot.site.caller := by
    change _ ∈ (s.program g).members r.dot.site.caller
    rw [same]; exact (Program.members_exact _ _ _).mpr ht
  exact sat _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨r,List.mem_filter.mpr ⟨mr,decide_eq_true rfl⟩,
      List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨mt,decide_eq_true mem⟩,m⟩⟩))

private theorem restore {Γ} (steps : Resolves g sc {} g.dots s)
    (check : (s.program g).Checks i Γ σ)
    (need : ∀ r ∈ s.guards, (s.program g).Inside i r.dot.site.caller →
      r.Required g.variance mode σ) :
    (Online.stage g s.plan).Checks i Γ σ ∧ GroupChecks g s mode i σ := by
  refine ⟨⟨?_,check.2⟩,read σ,?_,?_⟩
  · intro j hj c mem
    exact check.1 j hj c (List.mem_append_left _ (List.mem_append_left _ mem))
  · rintro r ⟨m,hr⟩
    have same : Agree g σ σ := fun _ _ => rfl
    refine (checks_exact steps m same (read_matches _ _) _).mpr ⟨?_,need _ m hr⟩
    intro c mem
    exact check.1 _ hr c (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,mem⟩)))
  · rintro r t ⟨mr,hr⟩ ⟨mt,ht⟩
    exact read_compatible
      (pair_used (s := s) (g := g) (i := i) mr mt hr ht (check.1 _ hr))
      (pair_used (s := s) (g := g) (i := i) mt mr ht hr (check.1 _ ht))

private theorem install {n} (steps : Resolves g sc {} g.dots s)
    (check : (Online.stage g s.plan).Checks i (At g s mode n) σ)
    (group : GroupChecks g s mode i σ) :
    ∃ τ, Agree g σ τ ∧ (s.program g).Checks i (At g s mode n) τ ∧
      ∀ r ∈ s.guards, (s.program g).Inside i r.dot.site.caller →
        r.Required g.variance mode τ := by
  obtain ⟨f,ready,consistent⟩ := group
  obtain ⟨τ,same,placed⟩ := place (steps.allocate trivial) σ f
  have agree : Agree g σ τ := fun _ m => (same _ (lt_after m)).symm
  have shifted := agree.checks steps check
  have localOk (r) (m : r ∈ s.guards) (src : (s.program g).Inside i r.dot.site.caller) :=
    (checks_exact steps m agree (placed _ m) _).mp (ready _ ⟨m,src⟩)
  refine ⟨τ,agree,⟨?_,shifted.2⟩,fun r m src => (localOk r m src).2⟩
  intro j src c mem
  rcases List.mem_append.mp mem with before | pair
  · rcases List.mem_append.mp before with old | added
    · exact shifted.1 _ src c old
    · obtain ⟨r,m,cl⟩ := List.mem_flatMap.mp added
      have eq : r.dot.site.caller = j := by
        apply Decidable.byContradiction
        intro ne
        cases a : r.action <;> simp [Guard.bound,a,ne] at cl
      subst j
      exact (localOk _ m src).1 _ cl
  · obtain ⟨r,e,rest⟩ := List.mem_flatMap.mp pair
    obtain ⟨t,a,m⟩ := List.mem_flatMap.mp rest
    obtain ⟨mr,eq⟩ := List.mem_filter.mp e
    obtain ⟨mt,inside⟩ := List.mem_filter.mp a
    have hr : (s.program g).Inside i r.dot.site.caller := by rw [of_decide_eq_true eq]; exact src
    have ht : (s.program g).Inside i t.dot.site.caller := by
      rw [← Program.members_exact,← Program.same_members ((Program.members_exact _ _ _).mpr src)]
      exact of_decide_eq_true inside
    exact (consistent _ _ ⟨mr,hr⟩ ⟨mt,ht⟩).links (placed _ mr) (placed _ mt) c m

theorem at_exact (steps : Resolves g sc {} g.dots s) (mode n) :
    Constrained.At (s.program g) s.guards mode n = At g s mode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i ρ t
    apply propext
    simp only [Constrained.At,ih,At]
    constructor
    · rintro ⟨dec,σ,cap,check,need,eq⟩
      obtain ⟨orig,group⟩ := restore (i := i) steps check need
      exact ⟨dec,σ,cap,orig,group,eq⟩
    · rintro ⟨dec,σ,cap,orig,group,eq⟩
      obtain ⟨τ,agree,check,need⟩ := install (i := i) steps orig group
      exact ⟨dec,τ,fun k m => (agree.capture k m).symm.trans (cap k m),
        check,need,eq.trans (agree.ty dec _)⟩

theorem instance_exact (steps : Resolves g sc {} g.dots s) (mode i ρ t) :
    Constrained.Instance (s.program g) s.guards mode i ρ t ↔ Instance g s mode i ρ t := by
  simp only [Constrained.Instance,Instance,at_exact steps]

theorem valid_exact (steps : Resolves g sc {} g.dots s) (ρ) :
    (s.program g).Valid ρ ↔ Valid g s ρ := by
  simp only [Program.Valid,Valid,← abstract_exact (s.program g) s.guards,instance_exact steps]
  rfl

end Fresh.Interval.Scc.Constrained.Direct
