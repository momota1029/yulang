import Yulang.PlanSurvival

/-!
One iteration over a selected mark of Atom::Return in Scheme::activate_routes.
The source row, its grant and the consumer answers for this mark are supplied.
The output is the argument of this particular insert, before union with any
other contributions. We check the observed binary search result by membership
in the strictly ordered key list, independently of the library implementation.
-/
namespace Yulang.PlanAtom

open PlanDecision (Graph Links Chain Route)
open PlanSurvival

abbrev Key := Nat × Nat

inductive Plan where
  | graph (nodes : Graph)
  | chain (head : Nat) (links : Links)

private def idle (order : List Nat) (survived : Option Bool) : Bool :=
  order.isEmpty && survived.isNone

private def run (plan : Option Plan) (inside : Mark) (uses forwards order : List Nat)
    (survived : Option Bool) : Bool :=
  match plan, survived with
  | none, _ => idle order survived
  | some (.graph nodes), some ok => checkGraph nodes order inside uses forwards ok
  | some (.chain head links), some ok =>
    order.isEmpty && checkChain head links inside uses forwards ok
  | some _, none => false

/-- None for search or survived means that the corresponding test was skipped.
Only an executed graph has a visit order. Release is attempted only when
the request survives. -/
def check (grant : Grant) (before inside : Mark) (removed : List Key) (plan : Option Plan)
    (uses forwards order : List Nat) (search survived : Option Bool) (emitted : Option Mark) : Bool :=
  inside == protect (allows grant before.1) before &&
  decide (removed.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) &&
  search == (if visible inside then some (removed.contains (inside.1, inside.2.1)) else none) &&
  (if search == some true then idle order survived
    else run plan inside uses forwards order survived) &&
  emitted == (if search != some true && survived.getD true
    then release (allows grant inside.1) inside else none)

def Exposed (grant : Grant) (before : Mark) : Prop :=
  Allowed grant before.1 ∧ Visible before

def Removed (grant : Grant) (before : Mark) (removed : List Key) : Prop :=
  Exposed grant before ∧ (before.1, before.2.1) ∈ removed

def HasPath (grant : Grant) (before : Mark) (uses forwards : List Nat) : Option Plan → Prop
  | none => True
  | some (.graph nodes) => ∃ tests, Route nodes 0 tests ∧
      ∀ t ∈ tests, Passes before (Exposed grant before) uses forwards t
  | some (.chain head links) => ∃ tests, Chain links head tests ∧
      ∀ t ∈ tests, Passes before (Exposed grant before) uses forwards t

def Emits (grant : Grant) (before : Mark) (removed : List Key) (plan : Option Plan)
    (uses forwards : List Nat) : Prop :=
  ¬Removed grant before removed ∧ HasPath grant before uses forwards plan

variable {grant : Grant} {before inside : Mark} {removed : List Key} {plan : Option Plan}
    {uses forwards order : List Nat} {search survived : Option Bool} {emitted : Option Mark}

private theorem run_exact (hb : checkBoundary grant before inside before = true)
    (h : run plan inside uses forwards order survived = true) :
    (survived = none ↔ plan = none) ∧ (survived = none → order = []) ∧
    (survived.getD true = true ↔ HasPath grant before uses forwards plan) := by
  cases plan with
  | none =>
    simp [run, idle] at h
    simp [h.1, h.2, HasPath]
  | some p =>
    cases survived with
    | none => cases p <;> contradiction
    | some ok =>
      cases p with
      | graph nodes =>
        exact ⟨by simp, by simp, (graph_boundary hb h).2⟩
      | chain head links =>
        exact ⟨by simp, by simp, (chain_boundary hb (Bool.and_eq_true_iff.mp h).2).2⟩

structure Exact (grant : Grant) (before inside : Mark) (removed : List Key) (plan : Option Plan)
    (uses forwards order : List Nat) (search survived : Option Bool) (emitted : Option Mark) : Prop where
  protected_mark : inside = protect (allows grant before.1) before
  sorted : removed.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2
  not_searched : search = none ↔ ¬Exposed grant before
  hit : search = some true ↔ Removed grant before removed
  not_run : survived = none ↔ Removed grant before removed ∨ plan = none
  no_visits : survived = none → order = []
  survival : ¬Removed grant before removed →
    (survived.getD true = true ↔ HasPath grant before uses forwards plan)
  output : ∀ mark, emitted = some mark ↔ mark = before ∧ Emits grant before removed plan uses forwards
  skipped : emitted = none ↔ Removed grant before removed ∨ ¬HasPath grant before uses forwards plan

theorem exact_of_check
    (h : check grant before inside removed plan uses forwards order search survived emitted = true) :
    Exact grant before inside removed plan uses forwards order search survived emitted := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨eq, sorted⟩, lookup⟩, step⟩, out⟩ := h
  subst inside
  have hb := boundary_protect grant before
  have vis : visible (protect (allows grant before.1) before) = true ↔ Exposed grant before :=
    (visible_iff _).trans (boundary_exact hb).2.1
  have missing : search = none ↔ ¬Exposed grant before := by
    rw [lookup, ← vis]
    split <;> simp [*]
  have hit : search = some true ↔ Removed grant before removed := by
    rw [lookup, Removed, ← vis]
    split <;> rename_i test <;> simp [test] <;> rfl
  change emitted = if (search != some true) = true ∧ survived.getD true = true then
    release (allows grant before.1) (protect (allows grant before.1) before) else none at out
  rw [release_protect] at out
  by_cases caught : search = some true
  · have blocked := hit.mp caught
    simp [caught, idle] at step
    simp [caught] at out
    exact ⟨rfl, sorted, missing, hit, by simp [blocked, step.2], fun _ => step.1,
      fun no => (no blocked).elim, by simp [out, Emits, blocked], by simp [out, blocked]⟩
  · have free := mt hit.mpr caught
    simp only [caught, ite_false] at step
    obtain ⟨ran, noVisits, result⟩ := run_exact hb step
    refine ⟨rfl, sorted, missing, hit, by simp [free, ran], noVisits, fun _ => result, ?_, ?_⟩
    · intro mark
      simp [out, caught, Emits, free, result, and_comm]
      exact fun _ => eq_comm
    · simp [out, caught, free, ← result]

theorem emitted_iff
    (h : check grant before inside removed plan uses forwards order search survived emitted = true)
    (mark : Mark) :
    emitted = some mark ↔ mark = before ∧ Emits grant before removed plan uses forwards :=
  (exact_of_check h).output mark

theorem mem_before_iff
    (h : check grant before inside removed plan uses forwards order search survived emitted = true) :
    before ∈ emitted ↔ ¬Removed grant before removed ∧ HasPath grant before uses forwards plan := by
  rw [Option.mem_def, emitted_iff h, and_iff_right rfl]
  rfl

theorem skipped_iff
    (h : check grant before inside removed plan uses forwards order search survived emitted = true) :
    emitted = none ↔ Removed grant before removed ∨ ¬HasPath grant before uses forwards plan :=
  (exact_of_check h).skipped

private theorem run_of_check
    (h : check grant before inside removed plan uses forwards order search survived emitted = true)
    (free : ¬Removed grant before removed) :
    run plan inside uses forwards order survived = true := by
  have miss := mt (exact_of_check h).hit.mp free
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq, miss, ite_false] at h
  exact h.1.2

/-- Recover the graph certificate for composition with a contraction proof.
No evidence about a plan skipped by the outer removal is required. -/
theorem graph_checked {nodes : Graph}
    (h : check grant before inside removed (some (.graph nodes)) uses forwards order
      search survived emitted = true)
    (free : ¬Removed grant before removed) :
    ∃ ok, survived = some ok ∧ checkGraph nodes order inside uses forwards ok = true := by
  have step := run_of_check h free
  cases survived with
  | none => contradiction
  | some ok => exact ⟨ok, rfl, step⟩

theorem chain_checked {head : Nat} {links : Links}
    (h : check grant before inside removed (some (.chain head links)) uses forwards order
      search survived emitted = true)
    (free : ¬Removed grant before removed) :
    order = [] ∧ ∃ ok, survived = some ok ∧ checkChain head links inside uses forwards ok = true := by
  have step := run_of_check h free
  cases survived with
  | none => contradiction
  | some ok =>
    simp only [run, Bool.and_eq_true_iff, List.isEmpty_iff] at step
    exact ⟨step.1, ok, rfl, step.2⟩

end Yulang.PlanAtom
