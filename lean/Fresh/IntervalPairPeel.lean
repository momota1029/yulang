import Fresh.IntervalPairHeight

/-!
Remove tasks with no remaining children. A survivor has an infinite
descent. Non-survivors have a common height bound independent of the
size of a solution.
-/
namespace Fresh.Interval.Rigid.Pair
open Refine

def pool (g : Graph) := tasks ⟨g.ns,g.ns⟩

def strip (v : Labels) (g : Graph) (xs : List Task) :=
  xs.filter fun t => (next v g t).any (fun u => decide (u ∈ xs))

def peel (v : Labels) (g : Graph) (xs : List Task) : List Task :=
  let ys := strip v g xs
  if _h : ys.length < xs.length then peel v g ys else xs
termination_by xs.length

variable {g : Graph} {v : Labels} {s : Span} {xs : List Task} {t : Task}

theorem pool_size (g) : (pool g).length = g.ns.length * (g.ns.length + 1) := by
  simp only [pool,tasks,List.length_flatMap,List.length_cons,List.length_map,
    List.map_const',List.sum_replicate_nat]

theorem in_pool (l : s.lo ⊆ g.ns) (r : s.hi ⊆ g.ns) : tasks s ⊆ pool g := by
  rintro ⟨_|x,u⟩ m
  · exact single.mpr (r (single.mp m))
  · exact both.mpr ⟨l (both.mp m).1,r (both.mp m).2⟩

theorem root_pool (g : Graph) (a) : tasks (g.span a) ⊆ pool g :=
  in_pool (fun _ m => ((span_lo _ _ _).mp m).1) (fun _ m => ((span_hi _ _ _).mp m).1)

theorem next_pool (v g t) : next v g t ⊆ pool g := by
  have step (g : Graph) (neg) : tasks (g.step (fragment t) neg) ⊆ pool g := by
    apply in_pool <;> exact fun _ m => (List.mem_filter.mp m).1
  unfold next
  split
  · split
    · exact root_pool _ _
    · exact step _ _
  · exact List.append_subset.mpr ⟨step _ _,step _ _⟩
  · exact List.nil_subset _

theorem stuck {xs} (m : t ∈ peel v g xs) : ∃ u ∈ next v g t, u ∈ peel v g xs := by
  rw [peel] at m ⊢
  split at m
  next yes => rw [dite_eq_left yes]; exact stuck m
  next no =>
    rw [dite_eq_right no]
    have yes : (next v g t).any (fun u => decide (u ∈ xs)) = true := by
      apply Decidable.byContradiction
      intro bad
      exact no (List.length_filter_lt_length_iff_exists.mpr ⟨t,m,bad⟩)
    simpa only [List.any_eq_true,decide_eq_true_eq] using yes
termination_by xs.length
decreasing_by assumption

theorem removed {n} (short : Short v g n t) (xs) : t ∉ peel v g xs := by
  induction n generalizing t with
  | zero => exact False.elim short
  | succ n ih =>
    intro m
    obtain ⟨u,h,q⟩ := stuck m
    exact ih (short u h) q

theorem height {xs} {n : Nat}
    (prev : ∀ t ∈ pool g, t ∉ xs → Short v g n t)
    (m : t ∈ pool g) (out : t ∉ peel v g xs) : Short v g (n + xs.length) t := by
  rw [peel] at out
  split at out
  next lt =>
    have more : ∀ a ∈ pool g, a ∉ strip v g xs → Short v g (n+1) a := by
      intro a p miss
      by_cases old : a ∈ xs
      · intro b h
        exact prev b (next_pool _ _ _ h) (fun hit => miss
          (List.mem_filter.mpr ⟨old,List.any_eq_true.mpr ⟨b,h,decide_eq_true hit⟩⟩))
      · exact (prev a p old).mono (Nat.le_succ _)
    exact (height more m out).mono (by omega)
  · exact (prev t m out).mono (Nat.le_add_right _ _)
termination_by xs.length
decreasing_by assumption

def finiteCheck (v : Labels) (g : Graph) :=
  let bad := peel v g (pool g)
  g.ns.all fun x => (tasks (g.span x)).all fun t => decide (t ∉ bad)

theorem finite_sound (ok : finiteCheck v g = true) :
    ∀ x ∈ g.ns, Bounded v g (pool g).length (g.span x) := by
  simp only [finiteCheck,List.all_eq_true,decide_eq_true_eq] at ok
  intro x m t p
  have d := height (n := 0) (fun _ h miss => False.elim (miss h)) (root_pool _ _ p) (ok x m t p)
  simpa using d

theorem finite_complete {ρ} (ok : Sat v g.edges ρ) : finiteCheck v g = true := by
  simp only [finiteCheck,List.all_eq_true,decide_eq_true_eq]
  intro x _ t m
  exact removed (finite ok (root ok x) (Nat.lt_succ_self _) _ m) _

theorem Kernel.finite_exact {j} (h : Kernel v g j)
    (ends : ∀ a b, (a,b) ∈ g.edges → a ∈ g.ns ∧ b ∈ g.ns) :
    finiteCheck v g = true ↔ ∃ ρ, Sat v g.edges ρ :=
  ⟨fun ok => ⟨_,h.model (finite_sound ok) ends⟩,fun ⟨_,sat⟩ => finite_complete sat⟩

end Fresh.Interval.Rigid.Pair
