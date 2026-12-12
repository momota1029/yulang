import Fresh.EffectLinkPrincipal

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Yulang Fresh.Interval

open Scc
variable {e : Block} {r s : Result e.size}

theorem fixed (h : r ∈ e.infer) (g : s ∈ e.infer) :
    r.group = s.group ∧ r.report.ops = s.report.ops := by
  obtain ⟨a,_,_,_,l⟩ := (e.inferred _).mp h
  obtain ⟨b,_,_,_,m⟩ := (e.inferred _).mp g
  exact ⟨Option.some.inj (a.symm.trans b),l.trans m.symm⟩

theorem resolved (h : r ∈ e.infer) : Online.Resolves e.group [] e.group.dots r.group.plan :=
  ((Online.infer_exact ..).mp ((e.inferred _).mp h).1).1

theorem captures (h : r ∈ e.infer) (ρ) :
    r.Offers ρ ↔ (e.group.program r.group.plan).Valid ρ ∧
      Allows (e.group.program r.group.plan) ρ r.route := by
  rw [Result.Offers,Online.query_exact ((e.inferred _).mp h).1,← meets]
  constructor
  · rintro ⟨_,plan,ok⟩
    rw [(resolved h).unique plan]
    exact ok
  · exact fun ok => ⟨_,resolved h,ok⟩

/-- Every invocation instantiates the whole component with one
    assignment, including method bodies reached via freshly added
    edges. This also applies to any other permitted capture assignment. -/
theorem frozen (h : r ∈ e.infer) {ρ} (off : r.Offers ρ)
    {i sig} (call : (i,sig) ∈ r.route) :
    let p := e.group.program r.group.plan
    ∃ (σ : Named.Env) (n : Nat),
      (∀ k ∈ e.group.captured, σ k = ρ k) ∧
      p.Checks i (p.At n) σ ∧
      Center.Le p.variance (Named.eval σ (p.ty i)) (Named.eval ρ sig.ty) ∧
      ∀ d m, (d,m) ∈ r.group.plan → p.Inside i d.site.caller →
        ∃ a, Named.eval σ d.receiver = .app m.owner a := by
  obtain ⟨t,⟨_|n,inst⟩,le⟩ := ((captures h ρ).mp off).2 _ call
  · contradiction
  obtain ⟨_,σ,cap,check,rfl⟩ := inst
  exact ⟨σ,n,cap,check,le,fun _ _ mem src => (resolved h).receiver check mem src⟩

/-- A method edge with a path back forces common membership, even
    when the return path uses other newly resolved methods. -/
theorem cycle (h : r ∈ e.infer) {d m} (hit : (d,m) ∈ r.group.plan)
    (back : Components.Path (e.group.program r.group.plan).graph m.target d.site.caller) :
    (e.group.program r.group.plan).Inside d.site.caller m.target := by
  let p := e.group.program r.group.plan
  have edge : Online.provider (d,m) ∈ p.calls := by
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(d,m),hit,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have valid := ((captures h _).mp (e.witnessed h)).1
  exact ⟨(valid.1 _ edge).2,Components.Path.next .refl (List.mem_map.mpr ⟨_,edge,rfl⟩),back⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
