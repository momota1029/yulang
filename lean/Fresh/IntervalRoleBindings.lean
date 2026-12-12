import Fresh.IntervalRoleTransport

/-!
Correspondence between local direct arguments and the equations
used during inference. In abstract mode only the declaration of the
role contributes a bound. Concrete mode also requires evidence.
-/
namespace Fresh.Interval.Scc.Constrained.Direct
open Named (eval)
open Result (assocSlot paramSlot)

variable {r t : Guard} {v : Center.Declarations} {mode : Mode} {σ τ : Named.Env}
  {f : Assignment} {g : Group} {s : Selection} {sc : Scopes}

theorem checks_exact (steps : Resolves g sc {} g.dots s) (m : r ∈ s.guards)
    (same : Agree g σ τ) (placed : Matches τ f r) (mode) :
    Checks g.variance mode σ f r ↔
      Center.Satisfies g.variance (r.bound r.dot.site.caller) τ ∧
      r.Required g.variance mode τ := by
  have site : r.dot ∈ g.dots := steps.sites.mem_iff.mp
    (List.mem_append_right _ (List.mem_map_of_mem m))
  have call : Online.producer r.dot ∈ (s.program g).calls :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem site))
  have atCaller : σ r.dot.site.caller = τ r.dot.site.caller := same.named (steps.closed _ call).1
  have atRecv := (same.dot site).1
  cases act : r.action with
  | member b =>
    obtain ⟨_,_,fb⟩ := (steps.origin m).resolve_left (by simp)
    rw [act] at fb
    exact False.elim fb.fixed
  | field k =>
    simp only [Checks,Guard.bound,act,Guard.Required,Guard.field_exact act,atCaller,atRecv]
    simp [Center.Satisfies]
  | role i a =>
    obtain ⟨par,out⟩ := placed _ _ act
    have argEq := a.congr (x := eval τ r.dot.receiver) (p := τ ∘ paramSlot r.start)
      (u := τ ∘ assocSlot r.start) par out
    have outputs (cat : Catalog) j :
        (∀ k ∈ a.outputs, cat.output i (eval τ r.dot.receiver) j k =
            some (τ (assocSlot r.start k))) ↔
        (∀ k ∈ a.outputs, cat.output i (eval τ r.dot.receiver) j k = some ((f r).outputs k)) :=
      forall_congr' fun k => forall_congr' fun h => by rw [out _ h]
    simp only [Checks,act,Guard.bound,↓reduceIte,Center.Satisfies,List.forall_mem_singleton,
      Center.Meaning,Result.lower_exact,eval,atRecv,atCaller,Guard.Required,Guard.role_exact act,
      argEq,outputs]
    constructor
    · rintro ⟨le,need⟩
      exact ⟨le,fun cat e => ⟨(need _ e).1,(need _ e).2,le⟩⟩
    · rintro ⟨le,need⟩
      exact ⟨le,fun cat e => ⟨(need _ e).1,(need _ e).2.1⟩⟩

theorem Compatible.links (compat : Compatible f r t)
    (left : Matches τ f r) (right : Matches τ f t) :
    Center.Satisfies v (r.links t) τ := by
  intro c m
  unfold Guard.links at m
  cases x : r.action <;> cases y : t.action <;> simp only [x,y] at m <;> try contradiction
  split at m
  · rename_i h
    obtain ⟨rfl,same,_⟩ := h
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp m
    have l := List.mem_eraseDups.mp (List.mem_filter.mp mem).1
    have u := of_decide_eq_true (List.mem_filter.mp mem).2
    exact ((left _ _ x).2 k l).trans ((compat _ _ _ x y same _ l u).trans
      ((right _ _ y).2 k u).symm)
  · contradiction

private theorem equation {i a b k} (x : r.action = .role i a)
    (y : t.action = .role i b) (same : r.dot.receiver = t.dot.receiver)
    (l : k ∈ a.outputs) (u : k ∈ b.outputs) (lt : r.start < t.start) :
    Center.Clause.same (assocSlot r.start k) (assocSlot t.start k) ∈ r.links t := by
  simp only [Guard.links,x,y,same,lt,and_self,↓reduceIte]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr l,decide_eq_true u⟩,rfl⟩

theorem read_compatible (l : Center.Satisfies v (r.links t) τ)
    (u : Center.Satisfies v (t.links r) τ) : Compatible (read τ) r t := by
  intro i a b x y same k ha hb
  change τ (assocSlot r.start k) = τ (assocSlot t.start k)
  rcases Nat.lt_trichotomy r.start t.start with lt | eq | gt
  · exact l _ (equation x y same ha hb lt)
  · rw [eq]
  · exact Eq.symm (u _ (equation y x same.symm hb ha gt))

end Fresh.Interval.Scc.Constrained.Direct
