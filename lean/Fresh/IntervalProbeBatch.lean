import Fresh.IntervalProbeIndex

namespace Fresh.Interval.Probe
open Scc Method LetPoly

variable (p : Program) (todo : List Dot) (a : Cache)

/-- The members list is canonical inside each component. The Rust
    implementation uses its dense component index as this key. -/
def keys := (todo.map fun d => p.members d.site.caller).eraseDups

def inputs (ids : List Nat) :=
  let calls := p.calls.filter fun c => decide (c.caller ∈ ids) &&
    (decide (c.target ∈ ids) || p.safe todo c.target)
  let formula := (Formula.free (ids.flatMap p.bounds)).both
    (conjoin (calls.map (p.call ids a)))
  Center.compile p.variance formula.clauses

abbrev Table := List (List Nat × Analysis)

def table := (keys p todo).map fun ids => (ids,analyze (inputs p todo a ids))

def lookup (ids : List Nat) : Table → Analysis
  | [] => ⟨fun _ => [],0⟩
  | (k,g) :: rest => if k = ids then g else lookup ids rest

theorem lookup_eq (d : Dot) (hit : d ∈ todo) :
    lookup (p.members d.site.caller) (table p todo a) =
      analyze (Center.compile p.variance (p.view todo a d.site.caller).clauses) := by
  have gen (ks : List (List Nat)) (i) (mem : i ∈ ks) :
      lookup i (ks.map fun k => (k,analyze (inputs p todo a k))) = analyze (inputs p todo a i) := by
    induction ks with
    | nil => contradiction
    | cons k ks ih =>
      rw [List.map_cons,lookup]
      split
      next eq => rw [eq]
      next ne => exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))
  exact gen (keys p todo) _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hit,rfl⟩))

def choose (ms : List Member) (t : Table) (d : Dot) :=
  match d.receiver with
  | .var i => Analysis.pick (lookup (p.members d.site.caller) t) i d.site.key ms
  | _ => Online.pick p todo ms a d

structure Report where
  scan : Online.Batch
  graphs : Nat
  trials : Nat

def report (ms : List Member) : Report :=
  let t := table p todo a
  ⟨Online.scan (choose p todo a ms t) todo,t.length,(t.map fun r => r.2.trials).sum⟩

def batch (ms : List Member) := (report p todo a ms).scan

theorem batch_eq (ms) (cov : ∀ k, p.variance k ≠ .invariant) :
    batch p todo a ms = Online.scan (Online.pick p todo ms a) todo := by
  suffices h : ∀ ds ⊆ todo,
      Online.scan (choose p todo a ms (table p todo a)) ds =
        Online.scan (Online.pick p todo ms a) ds from h _ (List.Subset.refl _)
  intro ds sub
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨hit,rest⟩ := List.cons_subset.mp sub
    have eq : choose p todo a ms (table p todo a) d = Online.pick p todo ms a d := by
      rw [choose]
      cases h : d.receiver with
      | var i =>
        simp only [lookup_eq p todo a d hit,analyze_pick]
        exact pick_eq p todo a d ms h cov
      | _ => rfl
    rw [Online.scan,Online.scan,eq,ih rest]

private theorem compact (xs : List (List Nat)) :
    xs.eraseDups.Nodup ∧ xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | k :: ks =>
    rw [List.eraseDups_cons,List.nodup_cons,List.length_cons,List.length_cons]
    have same : (k == k) = true := beq_iff_eq.mpr rfl
    exact ⟨⟨by
      intro h
      have ne := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      rw [same] at ne
      contradiction,(compact _).1⟩,
      Nat.succ_le_succ (Nat.le_trans (compact _).2 (List.length_filter_le _ _))⟩
termination_by xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem table_bound :
    ((table p todo a).map Prod.fst).Nodup ∧ (table p todo a).length ≤ todo.length := by
  have h := compact (todo.map fun d => p.members d.site.caller)
  simpa [table,keys,Function.comp_def] using h

/-- These are the actual inputs to the shared closures in this round.
    Only the proof needs the list. -/
def sources := (keys p todo).map (inputs p todo a)

def trials (cs : Constraints) := (analyze cs).trials

theorem report_eq (ms) (cov : ∀ k, p.variance k ≠ .invariant) :
    report p todo a ms = ⟨Online.scan (Online.pick p todo ms a) todo,
      (sources p todo a).length,((sources p todo a).map trials).sum⟩ := by
  rw [← batch_eq p todo a ms cov]
  simp only [report,batch,table,sources,List.length_map,List.map_map,Function.comp_def,trials]

end Fresh.Interval.Probe
