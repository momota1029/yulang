import Fresh.IntervalQualifiedLet

/-!
One specialization, one shared witness for nominal owners and for
every suspended requirement of this component. In particular, a field
cannot rescue a failed role lookup, even after the argument is fixed.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (eval)

variable {g : Group} {sc : Scopes} {s : Selection} {x : Output} {cat : Catalog}
  {i n : Nat} {ρ σ : Named.Env} {t : Named.Value}

theorem Resolves.receiver (steps : Resolves g sc {} g.dots s)
    (check : (s.program g).Checks i (At (s.program g) s.guards (some cat) n) σ)
    {d m} (mem : (d,m) ∈ s.plan) (inside : (s.program g).Inside i d.site.caller) :
    ∃ a, eval σ d.receiver = .app m.owner a := by
  let p := s.program g
  let c := Online.provider (d,m)
  have call : c ∈ p.calls := List.mem_append_right _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  have use : p.Accepts i (p.At n) σ c := by
    rcases check.2 c call inside with localCall | ⟨out,u,h,le⟩
    · exact .inl localCall
    · exact .inr ⟨out,u,forget h,le⟩
  obtain ⟨a,decl⟩ := (steps.registered mem).resolve_left (by simp)
  apply Program.owner_of_call use (payload := a)
  change (g.param m.target).ty = _
  rw [decl]; rfl

theorem frozen (run : infer g sc = some x)
    (use : (x.get i).Offers x.variance (some cat) ρ t) :
    ∃ σ : Named.Env, (∀ k ∈ g.captured, σ k = ρ k) ∧
      t = eval σ ((x.selection.program g).ty i) ∧
      (∀ d m, (d,m) ∈ x.selection.plan → (x.selection.program g).Inside i d.site.caller →
        ∃ a, eval σ d.receiver = .app m.owner a) ∧
      (∀ r ∈ x.selection.guards, (x.selection.program g).Inside i r.dot.site.caller →
        r.Holds g.variance cat σ) := by
  obtain ⟨steps,_,_⟩ := (infer_exact _ _ _).mp run
  obtain ⟨_|n,h⟩ := (instance_exact run _ _ _ _).mp use
  · contradiction
  · obtain ⟨_,σ,cap,check,need,eq⟩ := h
    exact ⟨σ,cap,eq,fun _ _ m src => steps.receiver check m src,
      fun r m src => need r m src _ rfl⟩

theorem missing_impl (run : infer g sc = some x) {r j b arg result}
    (mem : r ∈ x.selection.guards) (inside : (x.selection.program g).Inside i r.dot.site.caller)
    (role : r.action = .role j b) (receiver : r.dot.receiver = (x.selection.program g).arg i)
    (bad : Qualified.unique (cat.evidence.visible j arg) = none) (ρ) :
    (x.get i).admits x.variance cat ρ (.arr arg result) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨σ,_,eq,_,need⟩ := frozen run ((Scheme.admits_exact _ _ _ _ _).mp h)
  obtain ⟨_,⟨impl,only,_⟩,_⟩ := (Guard.role_exact role _ _ _).mp (need _ mem inside)
  have argEq := (Named.Tree.arr.inj eq).1
  rw [receiver,← argEq] at only
  rw [(Qualified.unique_exact _ _).mpr only] at bad
  contradiction

end Fresh.Interval.Scc.Constrained
