import Fresh.IntervalProbeRun

/-!
Count proposals across the entire sequence of shared receiver closures.
The reference scan determines the input sizes. The executable needs no
trace and does not compute subterm counts.
-/
namespace Fresh.Interval.Probe
open Scc

def history (g : Group) (acc : Plan) (todo : List Dot) (a : Cache) : List (List Dot × List Constraints) :=
  let p := Online.stage g acc
  if p.closed then
    let saved := p.warm todo a
    if todo.isEmpty then []
    else
      let first := sources p todo saved
      let r := Online.scan (Online.pick p todo g.registry saved) todo
      if _stuck : r.chosen = [] then [(todo,first)]
      else (todo,first) :: history g (acc ++ r.chosen) r.pending saved
  else []
termination_by todo.length
decreasing_by exact Online.progress _stuck

variable (g : Group) (cov : ∀ k, g.variance k ≠ .invariant)

def trace (acc todo a) := (history g acc todo a).flatMap Prod.snd

private theorem pending (f) (ds) : (Online.scan f ds).pending ⊆ ds := by
  induction ds with
  | nil => exact List.Subset.refl _
  | cons d ds ih =>
    cases h : f d
    · simp only [Online.scan,h,Online.Batch.keep]
      exact List.cons_subset.mpr ⟨.head _,List.subset_cons_of_subset _ ih⟩
    · simp only [Online.scan,h,Online.Batch.add]
      exact List.subset_cons_of_subset _ ih

theorem history_subset (acc todo a) :
    (history g acc todo a).flatMap Prod.fst ⊆ todo := by
  rw [history]
  dsimp only
  split
  · split
    · exact List.nil_subset _
    · split
      · simp
      next more =>
        let p := Online.stage g acc
        let saved := p.warm todo a
        let f := Online.pick p todo g.registry saved
        let r := Online.scan f todo
        have lt : r.pending.length < todo.length := Online.progress more
        have sub := history_subset (acc ++ r.chosen) r.pending saved
        rw [List.flatMap_cons]
        exact List.append_subset.mpr ⟨List.Subset.refl _,List.Subset.trans sub (pending f todo)⟩
  · exact List.nil_subset _
termination_by todo.length
decreasing_by exact lt

theorem run_trace (acc todo a) :
    (run g cov acc todo a).graphs = (trace g acc todo a).length ∧
    (run g cov acc todo a).trials = ((trace g acc todo a).map trials).sum := by
  rw [run,trace,history]
  dsimp only
  split
  · split
    · exact ⟨rfl,rfl⟩
    · rw [report_eq _ _ _ _ cov]
      dsimp only
      split
      · simp
      next more =>
        let p := Online.stage g acc
        let saved := p.warm todo a
        let r := Online.scan (Online.pick p todo g.registry saved) todo
        have lt : r.pending.length < todo.length := Online.progress more
        obtain ⟨graphs,work⟩ := run_trace (acc ++ r.chosen) r.pending saved
        rw [List.flatMap_cons,List.length_append,List.map_append,List.sum_append]
        exact ⟨congrArg (_ + ·) graphs,congrArg (_ + ·) work⟩
  · exact ⟨rfl,rfl⟩
termination_by todo.length
decreasing_by exact lt

def limit (e n : Nat) := e + n * (n - 1) * (n + 1)

theorem trials_le (cs : Constraints) {e n} (edges : cs.length ≤ e)
    (width : (nodes cs).length ≤ n) : trials cs ≤ limit e n := by
  obtain ⟨m,t⟩ := (Indexed.build cs).bound
  have cap := Nat.le_trans m (Nat.mul_le_mul width (Nat.sub_le_sub_right width 1))
  exact Nat.le_trans t (Nat.add_le_add edges (Nat.mul_le_mul cap (Nat.succ_le_succ width)))

theorem total_trials :
    (run g cov [] g.dots []).trials ≤
      ((trace g [] g.dots []).map fun cs => limit cs.length (nodes cs).length).sum := by
  rw [(run_trace g cov [] g.dots []).2]
  generalize trace g [] g.dots [] = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons cs xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (trials_le cs (Nat.le_refl _) (Nat.le_refl _)) ih

theorem infer_trials (e n : Nat) (sizes : ∀ cs ∈ trace g [] g.dots [],
    cs.length ≤ e ∧ (nodes cs).length ≤ n) :
    2 * (run g cov [] g.dots []).trials ≤
      g.dots.length * (g.dots.length + 1) * limit e n := by
  have total (xs : List Constraints)
      (le : ∀ cs ∈ xs, cs.length ≤ e ∧ (nodes cs).length ≤ n) :
      (xs.map trials).sum ≤ xs.length * limit e n := by
    induction xs with
    | nil => simp
    | cons cs xs ih =>
      obtain ⟨⟨edges,width⟩,tail⟩ := List.forall_mem_cons.mp le
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih tail) (trials_le _ edges width)
  obtain ⟨count,work⟩ := run_trace g cov [] g.dots []
  have bound := total _ sizes
  rw [← count,← work] at bound
  refine Nat.le_trans (Nat.mul_le_mul_left 2 bound) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (infer_bound g cov).2.2

end Fresh.Interval.Probe
