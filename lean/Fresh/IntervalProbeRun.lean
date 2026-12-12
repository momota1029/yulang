import Fresh.IntervalProbeBatch

namespace Fresh.Interval.Probe
open Scc

structure Meter where
  result : Option Scc.Output
  rounds : Nat
  graphs : Nat
  trials : Nat

def budget : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + budget n

theorem twice_budget (n) : 2 * budget n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [budget,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]; omega

theorem step_budget {m n} (h : m < n) : n + budget m ≤ budget n := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [budget]
    apply Nat.add_le_add_left
    have le := Nat.le_of_lt_succ h
    have cmp := Nat.mul_le_mul le (Nat.succ_le_succ le)
    rw [← twice_budget,← twice_budget] at cmp
    omega

variable (g : Group) (cov : ∀ k, g.variance k ≠ .invariant)
include cov in
theorem progress (acc todo a) (h : (batch (Online.stage g acc) todo a g.registry).chosen ≠ []) :
    (batch (Online.stage g acc) todo a g.registry).pending.length < todo.length := by
  rw [batch_eq _ _ _ _ cov] at *
  exact Online.progress h

/-- Count shared closures, including the last unsuccessful scan. This
    only counts receiver analysis, not validation or scheme construction. -/
def run (g : Group) (cov : ∀ k, g.variance k ≠ .invariant)
    (acc : Plan) (todo : List Dot) (a : Cache) : Meter :=
  let p := Online.stage g acc
  if p.closed then
    let saved := p.warm todo a
    if todo.isEmpty then ⟨(p.publish saved).validate.map (Scc.Output.mk acc),0,0,0⟩
    else
      let w := report p todo saved g.registry
      let r := w.scan
      if _stuck : r.chosen = [] then ⟨none,1,w.graphs,w.trials⟩
      else
        let tail := run g cov (acc ++ r.chosen) r.pending saved
        ⟨tail.result,tail.rounds+1,w.graphs+tail.graphs,w.trials+tail.trials⟩
  else ⟨none,0,0,0⟩
termination_by todo.length
decreasing_by exact progress g cov _ _ _ _stuck

theorem run_spec (acc todo a) :
    (run g cov acc todo a).result = Online.run g acc todo a ∧
    (run g cov acc todo a).rounds ≤ todo.length ∧
    (run g cov acc todo a).graphs ≤ budget todo.length := by
  rw [run,Online.run]
  dsimp only
  split
  · split
    · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
    next nonempty =>
      let p := Online.stage g acc
      let saved := p.warm todo a
      have size : (keys p todo).length ≤ todo.length := by
        simpa only [table,List.length_map] using (table_bound p todo saved).2
      have pos : 0 < todo.length := by cases todo <;> simp_all
      rw [report_eq _ _ _ _ cov]
      simp only [sources,List.length_map]
      split
      · exact ⟨rfl,pos,Nat.le_trans (by omega : (keys p todo).length ≤ todo.length + budget 0)
          (step_budget pos)⟩
      next more =>
        let r := Online.scan (Online.pick p todo g.registry saved) todo
        have lt : r.pending.length < todo.length := Online.progress more
        obtain ⟨eq,rounds,graphs⟩ := run_spec (acc ++ r.chosen) r.pending saved
        exact ⟨eq,Nat.le_trans (Nat.succ_le_succ rounds) lt,
          Nat.le_trans (Nat.add_le_add size graphs) (step_budget lt)⟩
  · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩
termination_by todo.length
decreasing_by exact lt

theorem infer_bound :
    let m := run g cov [] g.dots []
    m.result = Online.infer g ∧ m.rounds ≤ g.dots.length ∧
      2 * m.graphs ≤ g.dots.length * (g.dots.length + 1) := by
  obtain ⟨eq,l,h⟩ := run_spec g cov [] g.dots []
  exact ⟨eq,l,by rw [← twice_budget]; exact Nat.mul_le_mul_left _ h⟩

end Fresh.Interval.Probe
