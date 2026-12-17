import Yulang.SccNormalize

/-! The sorted, duplicate-free quotient preserves every read of the
original graph. The scan bound counts every original edge, including
self loops and duplicates that disappear. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep

variable {g : Graph} {s : State} {done : Nat → Prop} {a : Group} {r : Result}
    {ss : List Nat} {i j k b : Nat}

open Local (arcCount)
variable {t : Trace} {as : List Group}

private theorem set_le (x : List (List Nat)) (i : Nat) (row : List Nat) :
    ((x.set i row).map List.length).sum ≤ (x.map List.length).sum + row.length := by
  induction x generalizing i with
  | nil => simp
  | cons a xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have := ih i
      omega

theorem step_le (m : Array Bool) :
    arcCount (step g m s a).out ≤ arcCount s.out + (a.members.flatMap (next g)).length := by
  have size : (choose a.leader (flag m a) (exits g s a)).edges.length ≤
      (a.members.flatMap (next g)).length := by
    apply Nat.le_trans _ (exits_le g s a)
    suffices ∀ r, Decision a.leader (flag m a) (exits g s a) r →
        r.edges.length ≤ (exits g s a).length from this _ (choose_spec ..)
    intro result choice
    cases choice <;> simp
  unfold step State.install arcCount
  dsimp only
  rw [Array.toList_setIfInBounds]
  exact Nat.le_trans (set_le ..) (Nat.add_le_add_left size _)

private theorem fold_le (g : Graph) (m : Array Bool) (s : State) (as : List Group) :
    arcCount (as.foldl (step g m) s).out ≤
      arcCount s.out + ((as.flatMap Group.members).flatMap (next g)).length := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.flatMap_append, List.length_append]
    have := step_le (g := g) (s := s) (a := a) m
    exact Nat.le_trans (ih _) (by omega)

theorem edges_le (valid : Bounded g) (order : Schedule g (fun _ => False) as) (ss : List Nat) :
    arcCount (reduce g ss as).after ≤ arcCount g := by
  have bound := fold_le g (mask g ss) (initial g.size) as
  rw [scan_once valid order,
    show arcCount (initial g.size).out = 0 by simp [initial, arcCount, List.sum_replicate_nat],
    Nat.zero_add] at bound
  exact bound

def finish (t : Trace) : Trace := {t with after := normalize t.after}

private theorem shape_after (ok : Local.shape t) :
    Bounded t.after ∧ t.after.size = t.before.size := by
  simp only [Local.shape, Bool.and_eq_true, beq_iff_eq] at ok
  have sizes := ok.1.1.1.1.1
  refine ⟨?_, sizes⟩
  intro i j mem
  have hi := source_lt mem
  rw [next, Array.getElem?_eq_getElem hi] at mem
  rw [sizes]
  exact of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true.mp ok.2 i hi) _ mem)

/-- Projection depends on adjacency membership. This also permits
implementations to use a small-row sort or omit a sort on ordered data. -/
theorem reindex (ok : Local.check t) {rows : Graph} (size : rows.size = t.after.size)
    (same : ∀ i j, j ∈ next rows i ↔ j ∈ next t.after i) :
    Local.check {t with after := rows} = true := by
  obtain ⟨bounds, inward, seed, forward, backward⟩ := Local.check_iff.mp ok
  obtain ⟨valid, before⟩ := shape_after bounds
  apply Local.check_iff.mpr
  refine ⟨?_, inward, seed, ?_, fun i j mem => backward i j ((same i j).mp mem)⟩
  · simp only [Local.shape, Bool.and_eq_true, beq_iff_eq] at bounds ⊢
    refine ⟨⟨⟨⟨⟨size.trans before, bounds.1.1.1.1.2⟩, bounds.1.1.1.2⟩,
      bounds.1.1.2⟩, bounds.1.2⟩, Array.all_eq_true.mpr ?_⟩
    intro i hi
    apply List.all_eq_true.mpr
    intro j mem
    apply decide_eq_true
    rw [← before]
    exact valid ((same i j).mp (by simpa [next, hi] using mem))
  · intro i j edge live
    have prior : Local.Live t j := by
      rcases live with seedAt | more
      · exact .inl seedAt
      · apply Or.inr
        change next rows (t.root j) ≠ [] at more
        obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ more
        exact List.ne_nil_of_mem ((same _ _).mp mem)
    exact (forward i j edge prior).imp_right (same _ _).mpr

theorem sorted_ok (ok : Local.check t) : Local.check (finish t) = true :=
  reindex ok (normalize_size t.after) fun _ _ => normalize_mem (shape_after
    (Local.check_iff.mp ok).bounds).1

theorem sorted_accepts (valid : Bounded g) (seeds : ∀ i ∈ ss, i < g.size)
    (order : Schedule g (fun _ => False) as) :
    (finish (reduce g ss as)).accepts = true :=
  Local.accepts (sorted_ok (certified valid seeds order))

theorem total_bound (valid : Bounded g) (order : Schedule g (fun _ => False) as)
    (ss : List Nat) :
    work g ss as + normalizationScans (reduce g ss as).after ≤
      11 * g.size + ss.length + 4 * arcCount g := by
  have bound := normalization_bound (reduce g ss as).after
  have size : (reduce g ss as).after.size = g.size := by
    obtain ⟨_, h, _⟩ := Correct.process valid order (start g ss)
    exact h.out
  rw [size] at bound
  have := edges_le valid order ss
  have := linear valid order ss
  omega

end Yulang.UnifiedInference.SccProjection.Sweep
