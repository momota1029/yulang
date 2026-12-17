import Yulang.SccLocal

/-! A sufficient source-level specification of the component fold.

An implementation can discard edges to components marked empty.
All other exits use their final target, so aliases can chain. The
rank used below is derived from reachability in the original graph.
It is proof-only and is never computed by the checker. -/
namespace Yulang.UnifiedInference.SccProjection.Local

variable {g : Graph} {t : Trace} {i j : Nat}

private def visits (g : Graph) (i : Nat) :=
  (List.range g.size).filter (reachable g i).contains

private theorem visit_iff : j ∈ visits g i ↔ j < g.size ∧ Path g i j := by
  simp [visits, Std.HashSet.contains_iff_mem, mem_reachable]

private theorem smaller (hi : i < g.size) (p : Path g i j) (external : ¬ Mutual g i j) :
    (visits g j).length < (visits g i).length := by
  have restrict : (visits g i).filter (reachable g j).contains = visits g j := by
    simp only [visits, List.filter_filter]
    apply List.filter_congr
    intro k _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Std.HashSet.contains_iff_mem, mem_reachable]
    exact and_iff_left_of_imp p.trans
  have subset : (visits g j).Sublist (visits g i) := restrict ▸ List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have here : i ∈ visits g i := visit_iff.mpr ⟨hi, .start⟩
  rw [← subset.eq_of_length_le le] at here
  exact external ⟨p, (visit_iff.mp here).2⟩

/-- The distinct exits of the SCC containing i, after discarding
empty inputs and following previous redirects. -/
def Exit (t : Trace) (active : Nat → Prop) (i target : Nat) :=
  ∃ x y, Mutual t.before i x ∧ y ∈ next t.before x ∧ ¬ Mutual t.before i y ∧
    active y ∧ t.root y = target

/-- `active` may conservatively keep empty components. A retained SCC
has its representative inside the SCC. A redirect goes to its unique
exit and cannot move a seed out of its own SCC. -/
structure Collapse (t : Trace) (active : Nat → Prop) : Prop where
  bounds : shape t = true
  constant : ∀ i j, Mutual t.before i j → t.root i = t.root j
  seeded : ∀ s ∈ t.seeds, Mutual t.before s (t.root s)
  live : ∀ i, Live t i → active i
  retained : ∀ i, i < t.before.size → Mutual t.before i (t.root i) →
    ∀ b, b ∈ next t.after (t.root i) ↔ Exit t active i b
  alias : ∀ i, i < t.before.size → ¬ Mutual t.before i (t.root i) →
    ∀ b, Exit t active i b ↔ t.root i = b
  stored : ∀ a b, b ∈ next t.after a → t.root a = a

namespace Collapse
variable {active : Nat → Prop}

/-- Every path inside one original component survives in its root class. -/
theorem inside (h : Collapse t active) (same : Mutual t.before i j) :
    Path (interior t) i j := by
  obtain ⟨p, back⟩ := same
  induction p with
  | start => exact .start
  | step path edge ih =>
    have here := ih (Path.trans (.step .start edge) back)
    exact .step here ((interior_edge t).mpr
      ⟨edge, h.constant _ _ ⟨.step .start edge, back.trans path⟩⟩)

/-- An unseeded single-exit SCC can forward through arbitrarily many
other aliases. Each such step strictly shrinks its reachable set. -/
theorem redirects (h : Collapse t active) (i : Nat) (hi : i < t.before.size) :
    Path (interior t) i (t.root i) := by
  by_cases keep : Mutual t.before i (t.root i)
  · exact h.inside keep
  obtain ⟨x, y, member, edge, external, _, eq⟩ := (h.alias i hi keep _).mpr rfl
  have valid := (shape_bounds h.bounds).1
  have toY : Path (interior t) i y :=
    .step (h.inside member) ((interior_edge t).mpr
      ⟨edge, (h.constant _ _ member).symm.trans eq.symm⟩)
  rw [← eq]
  exact toY.trans (redirects h y (valid edge))
termination_by (visits t.before i).length
decreasing_by exact smaller hi (.step member.1 edge) external

theorem check_ok (h : Collapse t active) : check t = true := by
  apply check_iff.mpr
  refine ⟨h.bounds, h.redirects, fun s seed => h.inside (h.seeded s seed).symm, ?_, ?_⟩
  · intro a b edge live
    by_cases same : Mutual t.before a b
    · exact .inl (h.constant a b same)
    have found : Exit t active a (t.root b) :=
      ⟨a, b, Mutual.refl _ _, edge, same, h.live b live, rfl⟩
    by_cases keep : Mutual t.before a (t.root a)
    · exact .inr ((h.retained a (source_lt edge) keep _).mpr found)
    · exact .inl ((h.alias a (source_lt edge) keep _).mp found)
  · intro a b edge
    have fixed := h.stored a b edge
    have keep : Mutual t.before a (t.root a) := by rw [fixed]; exact Mutual.refl _ _
    have ha : a < t.before.size := by
      have ok := h.bounds
      simp only [shape, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨size, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
      rw [← size]
      exact source_lt edge
    obtain ⟨x, y, member, old, _, _, target⟩ :=
      (h.retained a ha keep b).mp (by rw [fixed]; exact edge)
    have source := (h.constant _ _ member).symm.trans fixed
    exact ⟨x, y, old, by rw [source]; exact h.inside member, source, target⟩

end Collapse

open Components (project within same_root read roots edge_iff idempotent)

/-- Keeping every SCC without extra elimination also passes the local
checker. This proof does not use agreement of any seed supports. -/
theorem ordinary (valid : Bounded g) {seeds : List Nat}
    (bounds : ∀ s ∈ seeds, s < g.size) : check (project g seeds) = true := by
  apply Collapse.check_ok (active := fun _ => True)
  have ok := Components.accepts valid bounds
  refine ⟨(Bool.and_eq_true_iff.mp ok).1, fun _ _ same => (same_root valid).mpr same,
    fun s _ => within valid s, fun _ _ => trivial, ?_, ?_, ?_⟩
  · intro a _ _ b
    change b ∈ next (Components.condense g (roots g)) (read (roots g) a) ↔ _
    rw [edge_iff valid]
    constructor
    · rintro ⟨ne, x, y, edge, source, target⟩
      have m : Mutual g a x := (same_root valid).mp source.symm
      refine ⟨x, y, m, edge, ?_, trivial, target⟩
      intro inside
      exact ne (((same_root valid).mpr inside).trans target)
    · rintro ⟨x, y, member, edge, external, _, target⟩
      have eq := (same_root valid).mpr member
      refine ⟨?_, x, y, edge, eq.symm, target⟩
      intro same
      exact external ((same_root valid).mp (same.trans target.symm))
  · intro a _ alias
    exact (alias (within valid a)).elim
  · intro a b edge
    obtain ⟨_, x, _, _, rfl, _⟩ := (edge_iff valid).mp edge
    exact idempotent valid x

end Yulang.UnifiedInference.SccProjection.Local
