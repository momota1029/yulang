import Fresh.IntervalCacheGrowth

/-!
Only components from which no outstanding dot can be reached may
publish their types. A pass runs in dependency order and skips old
entries. The result contains exactly the permitted declarations.
-/
namespace Fresh.Interval.Scc
open Components (Path reachable reach_exact)

def Clean (a : Cache) (todo : List Dot) :=
  ∀ d ∈ todo, ¬ Known a d.site.caller

namespace Program

def Safe (p : Program) (todo : List Dot) (i : Nat) :=
  ∀ d ∈ todo, ¬ Path p.graph i d.site.caller

def safe (p : Program) (todo : List Dot) (i : Nat) :=
  todo.all fun d => decide (d.site.caller ∉ reachable p.graph i)

theorem safe_exact (p : Program) (todo i) : p.safe todo i = true ↔ p.Safe todo i := by
  simp [Safe,safe,List.all_eq_true,reach_exact]

def warm (p : Program) (todo : List Dot) (a : Cache) :=
  p.run (p.order.filter (p.safe todo)) a

structure Ready (p : Program) (todo : List Dot) (a : Cache) : Prop where
  built : p.Built a
  clean : Clean a todo
  full : ∀ i ∈ p.names, p.Safe todo i → Known a i

variable {p : Program} {i j : Nat} {todo : List Dot} {a : Cache}

theorem Safe.down (h : p.Safe todo i) (path : Path p.graph i j) : p.Safe todo j :=
  fun d m back => h d m (path.trans back)

theorem Ready.exact (h : p.Ready todo a) (i) :
    Known a i ↔ i ∈ p.names ∧ p.Safe todo i := by
  constructor
  · intro known
    refine ⟨h.built.declared known,?_⟩
    intro d m path
    apply h.clean d m
    generalize d.site.caller = j at path ⊢
    induction path with
    | refl => exact known
    | next _ edge ih => exact h.built.edge ih edge
  · exact fun ⟨dec,s⟩ => h.full i dec s

private theorem pass (ok : p.Closed) (xs : List Nat)
    (allowed : ∀ i ∈ xs, i ∈ p.names ∧ p.Safe todo i)
    (sorted : xs.Pairwise (fun i j => p.rank i ≤ p.rank j))
    (built : p.Built a) (clean : Clean a todo)
    (covered : ∀ j ∈ p.names, p.Safe todo j → j ∉ xs → Known a j) :
    p.Ready todo (p.run xs a) := by
  induction xs generalizing a with
  | nil => exact ⟨built,clean,fun j m s => covered j m s (by simp)⟩
  | cons i xs ih =>
    obtain ⟨⟨dec,s⟩,ds⟩ := List.forall_mem_cons.mp allowed
    obtain ⟨low,sorted⟩ := List.pairwise_cons.mp sorted
    have prev (j) (m : j ∈ p.names) (sj : p.Safe todo j) (absent : j ∉ xs) (ne : j ≠ i) :=
      covered j m sj (fun h => (List.mem_cons.mp h).elim ne absent)
    rw [run]
    cases hit : fetch a i with
    | some q =>
      apply ih ds sorted built clean
      intro j m sj absent
      by_cases eq : j = i
      · subst j; simp [Known,hit]
      · exact prev j m sj absent eq
    | none =>
      have avail : p.Available a i := by
        intro c mem src out
        have lt := earlier ok dec mem src out
        have path := ((members_exact _ _ _).mp src).2.1
        have edge : (c.caller,c.target) ∈ p.graph := List.mem_map.mpr ⟨_,mem,rfl⟩
        exact prev _ (ok c mem).2 (s.down (path.next edge))
          (fun m => Nat.not_le_of_lt lt (low _ m)) (fun eq => Nat.lt_irrefl _ (eq ▸ lt))
      apply ih ds sorted (.push built dec hit avail)
      · intro d m known
        rcases (known_cons _ _ _).mp known with mem | old
        · exact s d m (((members_exact _ _ _).mp mem).2.1)
        · exact clean d m old
      · intro j m sj absent
        apply (known_cons _ _ _).mpr
        by_cases eq : j = i
        · subst j; exact .inl (self dec)
        · exact .inr (prev j m sj absent eq)

theorem warm_exact (ok : p.Closed) (built : p.Built a) (clean : Clean a todo) :
    p.Ready todo (p.warm todo a) := by
  apply pass ok _ _ (p.ordered.sublist List.filter_sublist) built clean
  · intro j m sj no
    exact False.elim (no (List.mem_filter.mpr ⟨by simpa [order] using m,
      (safe_exact _ _ _).mpr sj⟩))
  · simp [order,safe_exact]

end Program
end Fresh.Interval.Scc
