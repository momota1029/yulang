import Fresh.IntervalComponentInference

/-!
A specialization of a function also witnesses all the selected methods
of its recursive component. Imported callees may use other assignments,
but only with the same captures.
-/
namespace Fresh.Interval.Scc
open Named (Value eval)
open LetPoly (Offers)

theorem Program.arguments {p : Program} {i n σ c}
    (use : p.Accepts i (p.At n) σ c) :
    ∃ τ : Named.Env, (∀ k ∈ p.captured, τ k = σ k) ∧
      (p.Inside i c.target → τ = σ) ∧
      Center.Le p.variance (eval σ c.arg) (eval τ (p.arg c.target)) ∧
      Center.Le p.variance (τ c.target) (eval σ c.out) := by
  rcases use with ⟨_,le⟩ | ⟨ext,t,h,le⟩
  · refine ⟨σ,fun _ _ => rfl,fun _ => rfl,?_⟩
    simpa only [ty,Call.ty,eval,Center.Le] using le
  · cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨_,τ,cap,_,rfl⟩ := h
      refine ⟨τ,cap,fun inScope => False.elim (ext inScope),?_⟩
      simpa only [ty,Call.ty,eval,Center.Le] using le

theorem Program.owner_of_call {p : Program} {i n σ c owner payload}
    (use : p.Accepts i (p.At n) σ c) (decl : p.arg c.target = .app owner payload) :
    ∃ a, eval σ c.arg = .app owner a := by
  obtain ⟨τ,_,_,le,_⟩ := Program.arguments use
  rw [decl,eval] at le
  cases e : eval σ c.arg with
  | var j => exact j.elim
  | any | atom | arr => simp [e,Center.Le] at le
  | app k a =>
    rw [e,Center.Le] at le
    exact ⟨a,by rw [le.1]⟩

namespace Group

theorem receiver_of_method {g : Group} {plan i n σ}
    (check : (g.program plan).Checks i ((g.program plan).At n) σ)
    {d m} (mem : (d,m) ∈ plan)
    (owner : ∃ x, g.param m.target = .method m.owner d.site.key x)
    (inside : (g.program plan).Inside i d.site.caller) :
    ∃ a, eval σ d.receiver = .app m.owner a := by
  let c : Call := ⟨d.site.caller,m.target,d.receiver,.var d.site.caller⟩
  have call : c ∈ (g.program plan).calls :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(d,m),mem,by simp [c]⟩)
  obtain ⟨x,decl⟩ := owner
  apply Program.owner_of_call (check.2 c call inside) (payload := x)
  change (g.param m.target).ty = _
  rw [decl]; rfl

theorem Selected.receiver {g : Group} {plan i n σ} (sel : g.Selected g.dots plan)
    (check : (g.program plan).Checks i ((g.program plan).At n) σ)
    {d m} (mem : (d,m) ∈ plan) (inside : (g.program plan).Inside i d.site.caller) :
    ∃ a, eval σ d.receiver = .app m.owner a := by
  exact receiver_of_method check mem (sel.owner mem) inside

theorem frozen {g : Group} {x i ρ t} (run : g.infer = some x)
    (use : Offers (x.exports.get i) x.exports.variance ρ t) :
    ∃ σ : Named.Env, (∀ k ∈ g.captured, σ k = ρ k) ∧
      t = eval σ ((g.program x.plan).ty i) ∧
      ∀ d m, (d,m) ∈ x.plan → (g.program x.plan).Inside i d.site.caller →
        g.block.Picks d.site m ∧ ∃ a, eval σ d.receiver = .app m.owner a := by
  obtain ⟨sel,ok⟩ := (infer_exact _ _).mp run
  obtain ⟨_|n,h⟩ := (Program.instance_exact ok i ρ t).mp use
  · contradiction
  · obtain ⟨_,σ,cap,check,eq⟩ := h
    exact ⟨σ,cap,eq,fun _ _ mem src => ⟨sel.chosen mem,sel.receiver check mem src⟩⟩

end Group
end Fresh.Interval.Scc
