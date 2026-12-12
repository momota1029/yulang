import Fresh.IntervalOnlinePlan

/-!
Moving the producer calls to the front of the graph changes neither
component membership nor the direct typing judgment. Thus the reference
judgment can use the original paired expansion of each dot.
-/
namespace Fresh.Interval.Scc.Online
open Components (Path)

variable {g : Group} {plan : Plan}

private theorem path_mono {p q : Program} (sub : p.calls ⊆ q.calls) {i j}
    (h : Path p.graph i j) : Path q.graph i j := by
  apply h.mono
  intro e m
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp m
  exact List.mem_map.mpr ⟨_,sub mem,rfl⟩

theorem Resolves.paths (steps : Resolves g [] g.dots plan) (i j) :
    Path (stage g plan).graph i j ↔ Path (g.program plan).graph i j :=
  ⟨path_mono (fun c => (steps.calls c).mp),path_mono (fun c => (steps.calls c).mpr)⟩

theorem Resolves.inside (steps : Resolves g [] g.dots plan) (i j) :
    (stage g plan).Inside i j ↔ (g.program plan).Inside i j := by
  simp only [Program.Inside,steps.paths]
  rfl

theorem Resolves.typing (steps : Resolves g [] g.dots plan) (n i ρ t) :
    (stage g plan).At n i ρ t ↔ (g.program plan).At n i ρ t := by
  induction n generalizing i ρ t with
  | zero => rfl
  | succ n ih =>
    simp only [Program.At,Program.Checks,Program.Accepts,steps.inside,steps.calls,ih]
    rfl

theorem Resolves.instance_eq (steps : Resolves g [] g.dots plan) :
    (stage g plan).Instance = (g.program plan).Instance := by
  funext i ρ t
  exact propext (exists_congr fun n => steps.typing n i ρ t)

theorem Resolves.valid (steps : Resolves g [] g.dots plan) (ρ) :
    (stage g plan).Valid ρ ↔ (g.program plan).Valid ρ := by
  simp only [Program.Valid,Program.Closed,steps.instance_eq,steps.calls]
  rfl

theorem Resolves.meets (steps : Resolves g [] g.dots plan) (qs ρ) :
    (stage g plan).Meets qs ρ ↔ (g.program plan).Meets qs ρ := by
  rw [Program.Meets,Program.Meets,steps.valid,steps.instance_eq]
  rfl

theorem Resolves.body (steps : Resolves g [] g.dots plan) (e ρ t) :
    (stage g plan).Typable e ρ t ↔ (g.program plan).Typable e ρ t := by
  rw [Program.Typable,Program.Typable,steps.valid,steps.instance_eq]
  rfl

end Fresh.Interval.Scc.Online
