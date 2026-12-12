import Fresh.IntervalSelection

/-!
Prove that the allocation used by discovery really gives independent
binders, even if a source index is sparse or two sites are identical.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (eval)

variable {g : Group} {sc : Scopes} {s final : Selection} {ds : List Dot}
  {n : Nat} {rs : List Guard}

theorem Layout.append (h : Layout n rs) {tail} (later : Layout (cursor n rs) tail) :
    Layout n (rs ++ tail) := by
  induction rs generalizing n with
  | nil => exact later
  | cons r rs ih =>
    obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,ih h later⟩

theorem Layout.lower (h : Layout n rs) {r} (m : r ∈ rs) : n ≤ r.start := by
  induction rs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨rfl,h⟩ := h
    rcases List.mem_cons.mp m with rfl | e
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h e)

theorem Layout.disjoint (h : Layout n rs) :
    rs.Pairwise (fun r t => r.stop ≤ t.start) := by
  induction rs generalizing n with
  | nil => exact .nil
  | cons r rs ih => exact .cons (fun _ m => h.2.lower m) (ih h.2)

theorem Resolves.allocate (h : Resolves g sc s ds final) (init : Layout (firstSlot g) s.guards) :
    Layout (firstSlot g) final.guards := by
  induction h with
  | done => exact init
  | step _ _ move _ ih =>
    apply ih
    cases move with
    | nominal => exact init
    | freeze _ _ fb => exact init.append fb.2.2

theorem Resolves.fresh (h : Resolves g sc {} g.dots final) :
    (∀ r ∈ final.guards, ∀ k ∈ sourceSlots g, k < r.start) ∧
    final.guards.Pairwise (fun r t => r.stop ≤ t.start) := by
  have placed := h.allocate trivial
  exact ⟨fun _ m _ k => Nat.lt_of_lt_of_le (lt_after k) (placed.lower m),placed.disjoint⟩

theorem Resolves.receiver_slots (h : Resolves g sc {} g.dots final) {r} (m : r ∈ final.guards) :
    ∀ k ∈ vars r.dot.receiver, k < r.start := by
  have e := h.sites.mem_iff.mp (List.mem_append_right _ (List.mem_map_of_mem m))
  intro k mem
  apply h.fresh.1 r m
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.dot,e,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))⟩)

namespace Result

/-- A witness can always be extended with arbitrary local parameters
    and outputs, preserving every slot outside the allocated range. -/
theorem realize (t : Result) (recv : Named.Term) (start : Nat)
    (before : ∀ k ∈ vars recv, k < start) (σ params outputs : Named.Env) :
    ∃ τ : Named.Env, (∀ k, k < start ∨ start + t.width ≤ k → τ k = σ k) ∧
      (∀ i ∈ t.params, τ (paramSlot start i) = params i) ∧
      (∀ i ∈ t.outputs, τ (assocSlot start i) = outputs i) ∧
      eval τ (t.lower recv start) = t.interpret (eval σ recv) params outputs := by
  let τ : Named.Env := fun k =>
    if start ≤ k ∧ k < start + t.width then
      if (k-start) % 2 = 0 then params ((k-start)/2) else outputs ((k-start)/2)
    else σ k
  have same (k) (e : k < start ∨ start + t.width ≤ k) : τ k = σ k := by
    unfold τ
    rw [ite_eq_right (by omega)]
  have par (i) (m : i ∈ t.params) : τ (paramSlot start i) = params i := by
    unfold τ
    rw [ite_eq_left (param_range m start)]
    unfold paramSlot
    rw [show (start+2*i-start)%2 = 0 by omega,ite_eq_left rfl,show (start+2*i-start)/2 = i by omega]
  have out (i) (m : i ∈ t.outputs) : τ (assocSlot start i) = outputs i := by
    unfold τ
    rw [ite_eq_left (assoc_range m start)]
    unfold assocSlot
    rw [ite_eq_right (by omega),show (start+2*i+1-start)/2 = i by omega]
  refine ⟨τ,same,par,out,?_⟩
  rw [lower_exact,vars_exact recv (σ := τ) (τ := σ) (fun k m => same k (.inl (before k m)))]
  exact t.congr par out

end Result

theorem Resolves.independent (h : Resolves g sc {} g.dots final)
    {r i t} (m : r ∈ final.guards) (role : r.action = .role i t)
    (σ params outputs : Named.Env) :
    ∃ τ : Named.Env, (∀ k ∈ sourceSlots g, τ k = σ k) ∧
      (∀ k, k < r.start ∨ r.stop ≤ k → τ k = σ k) ∧
      eval τ (t.lower r.dot.receiver r.start) = t.interpret (eval σ r.dot.receiver) params outputs := by
  obtain ⟨τ,same,_,_,eq⟩ := t.realize _ _ (h.receiver_slots m) σ params outputs
  exact ⟨τ,fun k e => same k (.inl (h.fresh.1 r m k e)),
    by simpa only [Guard.stop,role,width] using same,eq⟩

end Fresh.Interval.Scc.Constrained
