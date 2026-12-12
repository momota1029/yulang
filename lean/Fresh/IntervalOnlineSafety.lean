import Fresh.IntervalOnlineTyping

/-!
Check intermediate information against every completion by calls
from still open sites, even before knowing which methods will be used.
-/
namespace Fresh.Interval.Scc

namespace Program

variable {p : Program} {extra : List Call} {a : Cache} {i j : Nat} {todo : List Dot}

theorem Built.preserve (built : p.Built a) (fresh : FreshCalls a extra)
    (ok : p.Closed) (later : (p.extend extra).Closed) (known : Known a j) (ρ t) :
    (p.extend extra).Instance j ρ t ↔ p.Instance j ρ t :=
  (exact_instance ((built.extend fresh).exact later known) ρ t).symm.trans
    (exact_instance (built.exact ok known) ρ t)

theorem Ready.preview (ready : p.Ready todo a) (fresh : FreshCalls a extra)
    (ok : p.Closed) (later : (p.extend extra).Closed)
    {d : Dot} (wait : d ∈ todo) (inside : (p.extend extra).Inside i d.site.caller)
    {σ n} (checks : (p.extend extra).Checks i ((p.extend extra).At n) σ) :
    p.Preview todo d.site.caller σ := by
  have lift {j} (m : p.Inside d.site.caller j) : (p.extend extra).Inside i j :=
    ⟨m.1,inside.2.1.trans (m.2.1.mono (subgraph p extra)),
      (m.2.2.mono (subgraph p extra)).trans inside.2.2⟩
  refine ⟨fun j m => checks.1 j (lift m),?_⟩
  intro c e src dst
  have call := checks.2 c (List.mem_append_left extra e) (lift src)
  rcases dst with localCall | safe
  · exact .inl ⟨localCall,call.elim And.right
      (fun h => False.elim (h.1 (lift localCall)))⟩
  · have known := ready.full c.target (ok c e).2 safe
    have out : ¬ (p.extend extra).Inside i c.target := fun m =>
      ready.clean d wait (ready.built.path known fresh (m.2.2.trans inside.2.1)).2
    obtain ⟨_,t,h,le⟩ := call.resolve_left (fun h => out h.1)
    exact .inr ⟨fun m => out (lift m),t,(ready.built.preserve fresh ok later known σ t).mp
      ⟨n,h⟩,le⟩

end Program

namespace Online

theorem Choice.future {p : Program} {todo ms d m} (ch : Choice p todo ms d m)
    (ok : p.Closed) (wait : d ∈ todo) {extra} (later : (p.extend extra).Closed)
    (origin : ∀ c ∈ extra, ∃ u ∈ todo, c.caller = u.site.caller)
    {i σ n} (inside : (p.extend extra).Inside i d.site.caller)
    (checks : (p.extend extra).Checks i ((p.extend extra).At n) σ) :
    Named.eval σ d.receiver = .any ∨ ∃ x, Named.eval σ d.receiver = .app m.owner x := by
  obtain ⟨a,ready,pick⟩ := ch
  have fresh : Program.FreshCalls a extra := by
    intro c e
    obtain ⟨u,mem,eq⟩ := origin c e
    rw [eq]
    exact ready.clean u mem
  exact Program.head_sound ok ready (d := d) pick.1.2.2
    (ready.preview fresh ok later wait inside checks)

variable {g : Group} {plan : Plan}

theorem Resolves.receiver (steps : Resolves g [] g.dots plan) {i σ n}
    (check : (g.program plan).Checks i ((g.program plan).At n) σ)
    {d m} (mem : (d,m) ∈ plan) (inside : (g.program plan).Inside i d.site.caller) :
    ∃ x, Named.eval σ d.receiver = .app m.owner x := by
  exact Group.receiver_of_method check mem ((steps.owner mem).resolve_left (by simp)) inside

theorem frozen {x : Output} {i ρ t} (run : infer g = some x)
    (use : LetPoly.Offers (x.exports.get i) x.exports.variance ρ t) :
    ∃ σ : Named.Env, (∀ k ∈ g.captured, σ k = ρ k) ∧
      t = Named.eval σ ((g.program x.plan).ty i) ∧
      ∀ d m, (d,m) ∈ x.plan → (g.program x.plan).Inside i d.site.caller →
        ∃ a, Named.eval σ d.receiver = .app m.owner a := by
  obtain ⟨steps,ok⟩ := (infer_exact _ _).mp run
  have h := (Program.instance_exact ok i ρ t).mp use
  rw [steps.instance_eq] at h
  obtain ⟨_|n,h⟩ := h
  · contradiction
  · obtain ⟨_,σ,cap,check,eq⟩ := h
    exact ⟨σ,cap,eq,fun _ _ mem src => steps.receiver check mem src⟩

end Online
end Fresh.Interval.Scc
