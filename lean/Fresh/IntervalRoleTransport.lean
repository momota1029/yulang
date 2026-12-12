import Fresh.IntervalRoleTyping

/-! Changing only the new centers preserves all original obligations. -/
namespace Fresh.Interval.Scc.Constrained.Direct
open Named (eval)

def Agree (g : Group) (σ τ : Named.Env) := ∀ k ∈ sourceSlots g, σ k = τ k

variable {g : Group} {sc : Scopes} {s : Selection} {σ τ : Named.Env} {i : Nat}

theorem Agree.capture (h : Agree g σ τ) (k) (m : k ∈ g.captured) : σ k = τ k :=
  h k (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ m))))

theorem Agree.named (h : Agree g σ τ) (m : i ∈ g.names) : σ i = τ i :=
  h i (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ m))))

theorem Agree.ty (h : Agree g σ τ) (m : i ∈ g.names) (plan) :
    eval σ ((Online.stage g plan).ty i) = eval τ ((Online.stage g plan).ty i) := by
  change Named.Tree.arr (eval σ (g.param i).ty) (σ i) = .arr (eval τ (g.param i).ty) (τ i)
  rw [h.named m]
  congr 1
  exact vars_exact _ fun k e => h k (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,List.mem_append_left _ e⟩))))

theorem Agree.dot (h : Agree g σ τ) {d} (m : d ∈ g.dots) :
    eval σ d.receiver = eval τ d.receiver ∧ eval σ d.arg = eval τ d.arg := by
  have both (k) (e : k ∈ vars d.arg ++ vars d.receiver) : σ k = τ k :=
    h k (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,m,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)⟩))
  exact ⟨vars_exact _ (fun k e => both k (List.mem_append_right _ e)),
    vars_exact _ (fun k e => both k (List.mem_append_left _ e))⟩

theorem Agree.call (h : Agree g σ τ) (steps : Resolves g sc {} g.dots s)
    {c} (m : c ∈ (Online.stage g s.plan).calls) : eval σ c.ty = eval τ c.ty := by
  have dec : c.caller ∈ g.names := (steps.closed c m).1
  simp only [Online.stage,Program.extend,Group.program,List.flatMap_nil,
    List.append_nil,List.mem_append] at m
  rcases m with (base | prod) | method
  · obtain ⟨a,e,rfl⟩ := List.mem_map.mp base
    have eq := vars_exact a.arg (σ := σ) (τ := τ) fun k t =>
      h k (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,e,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t)⟩)))
    simp only [Call.ty,eval,eq,h.named dec]
  · obtain ⟨d,e,rfl⟩ := List.mem_map.mp prod
    simp only [Call.ty,Online.producer,eval,(h.dot e).1,(h.dot e).2]
  · obtain ⟨⟨d,b⟩,e,rfl⟩ := List.mem_map.mp method
    have m : d ∈ g.dots := steps.sites.mem_iff.mp
      (List.mem_append_left _ (List.mem_map_of_mem e))
    change d.site.caller ∈ g.names at dec
    simp only [Call.ty,Online.provider,eval,(h.dot m).1,h.named dec]

theorem Agree.bounds (h : Agree g σ τ) (m : i ∈ g.names)
    (sat : Center.Satisfies g.variance (g.bounds i) σ) :
    Center.Satisfies g.variance (g.bounds i) τ := by
  intro c e
  have eq (k) (mem : k ∈ mentions c) : σ k = τ k :=
    h k (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,m,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,e,mem⟩)⟩))))
  have old := sat c e
  cases c with
  | le a b =>
    rw [mentions,List.forall_mem_append] at eq
    rw [Center.Meaning,vars_exact a eq.1,vars_exact b eq.2] at old
    exact old
  | same a b =>
    simp only [mentions,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true] at eq
    rw [Center.Meaning,eq.1,eq.2] at old
    exact old
  | within k lo hi =>
    rw [mentions,List.forall_mem_cons] at eq
    have same (t) (mem : t ∈ lo ++ hi) :=
      vars_exact t (fun j e => eq.2 j (List.mem_flatMap.mpr ⟨_,mem,e⟩))
    constructor
    · intro t e
      rw [← eq.1,← same t (List.mem_append_left _ e)]
      exact old.1 t e
    · intro t e
      rw [← eq.1,← same t (List.mem_append_right _ e)]
      exact old.2 t e

theorem captured {mode n t} (cap : ∀ k ∈ g.captured, σ k = τ k)
    (h : At g s mode n i σ t) : At g s mode n i τ t := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨m,γ,ag,rest⟩ := h
    exact ⟨m,γ,fun k e => (ag k e).trans (cap k e),rest⟩

theorem Agree.checks (h : Agree g σ τ) (steps : Resolves g sc {} g.dots s) {mode n}
    (check : (Online.stage g s.plan).Checks i (At g s mode n) σ) :
    (Online.stage g s.plan).Checks i (At g s mode n) τ := by
  refine ⟨fun j src => h.bounds src.1 (check.1 j src),?_⟩
  intro c m src
  rw [Program.Accepts,← h.call steps m,← h.ty (steps.closed c m).2 s.plan]
  rcases check.2 c m src with localCall | ⟨out,u,sub,le⟩
  · exact .inl localCall
  · exact .inr ⟨out,u,captured h.capture sub,le⟩

end Fresh.Interval.Scc.Constrained.Direct
