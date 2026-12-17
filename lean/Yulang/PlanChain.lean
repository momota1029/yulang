import Yulang.PlanSurvival

/-!
Compare a shared chain in batch_plans with the graph projected separately
for the same input. The graph walk starts at output 1. The chain starts
at the input end, so its tests occur in reverse order on the walk.
Only the suffix selected by head participates in this comparison.
-/
namespace Yulang.PlanChain

open PlanDecision (Graph Links Test Route Chain follow nextBy NeedsRelease Direct)
open ReachCertificate (Reaches)

private def consume : Test → Bool
  | .consume _ _ => true
  | _ => false

private def equal : Test → Test → Bool
  | .copy, .copy => true
  | .consume r a, .consume s b => r == s && a == b
  | _, _ => false

private def node (graph : Graph) (i j : Nat) (t : Test) : Bool :=
  match graph[i]? with
  | some (incoming, u) => incoming == [j] && equal u t
  | none => false

private def scan (graph : Graph) : Nat → List Nat → List Test → Bool
  | 0, [], [] => true
  | i + 1, j :: rest, t :: ts => node graph i j t && scan graph j rest ts
  | _, _, _ => false

/-- Require full coverage, including graph nodes outside any passing path.
Such nodes still count when scanning for a restriction to release. -/
def check (graph : Graph) (head : Nat) (links : Links) (order : List Nat) : Bool :=
  decide (order.Perm (List.range (graph.length + 1))) &&
  match order, follow links head head with
  | 1 :: rest, some tests =>
    tests.all consume && scan graph 1 rest (.copy :: tests.reverse)
  | _, _ => false

/-- The recorded successor is the unique predecessor of this graph node. -/
inductive Walk (graph : Graph) : Nat → List Nat → List Test → Prop where
  | done : Walk graph 0 [0] []
  | step {i j : Nat} {rest : List Nat} {t : Test} {ts : List Test} :
      graph[i]? = some ([j], t) → Walk graph j rest ts →
      Walk graph (i + 1) ((i + 1) :: rest) (t :: ts)

variable {graph : Graph} {head i j : Nat} {links : Links} {order : List Nat}
    {t : Test} {tests ts : List Test}

private theorem node_exact (h : node graph i j t = true) :
    graph[i]? = some ([j], t) := by
  unfold node at h
  split at h
  · next incoming u eq =>
    obtain ⟨e, ok⟩ := Bool.and_eq_true_iff.mp h
    have same : u = t := by cases u <;> cases t <;> simp_all [equal]
    rw [eq, beq_iff_eq.mp e, same]
  · contradiction

private theorem scan_walk (h : scan graph i order tests = true) :
    Walk graph i (i :: order) tests := by
  induction tests generalizing i order with
  | nil =>
    cases i <;> cases order <;> simp only [scan] at h <;> try contradiction
    exact .done
  | cons t ts ih =>
    cases i <;> cases order <;> simp only [scan, Bool.and_eq_true_iff] at h <;> try contradiction
    exact .step (node_exact h.1) (ih h.2)

theorem exact_of_check (h : check graph head links order = true) :
    order.Perm (List.range (graph.length + 1)) ∧
    ∃ tests, follow links head head = some tests ∧ Chain links head tests ∧
      (∀ t ∈ tests, ∃ r grant, t = Test.consume r grant) ∧
      Walk graph 1 order (.copy :: tests.reverse) := by
  obtain ⟨perm, trace⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true perm, ?_⟩
  split at trace
  · next _ rest tests eq =>
    obtain ⟨only, seen⟩ := Bool.and_eq_true_iff.mp trace
    refine ⟨tests, eq, PlanDecision.followed eq, ?_, scan_walk seen⟩
    intro t mem
    have cons := List.all_eq_true.mp only t mem
    cases t <;> simp_all [consume]
  · contradiction

private theorem complete (w : Walk graph i order tests) (r : Route graph i ts) :
    Route graph 0 (tests.reverse ++ ts) := by
  induction w generalizing ts with
  | done => simpa using r
  | step atNode _ ih =>
    simpa using ih (.step r atNode (List.mem_singleton.mpr rfl))

private theorem suffix (w : Walk graph 1 order tests) (r : Route graph i ts) :
    ∃ rest remaining, Walk graph i rest remaining ∧ remaining.reverse ++ ts = tests.reverse := by
  induction r with
  | output => exact ⟨order, tests, w, by simp⟩
  | step _ entry mem ih =>
    obtain ⟨_, _, step, eq⟩ := ih
    cases step with
    | step atNode tail =>
      rw [atNode] at entry
      cases entry
      rw [List.mem_singleton.mp mem]
      exact ⟨_, _, tail, by simpa using eq⟩

/-- The entire input-to-output sequence, including repeated occurrences
of identical receiver tests, is fixed by the selected suffix. -/
theorem route_iff (h : check graph head links order = true)
    (seen : follow links head head = some tests) (ts : List Test) :
    Route graph 0 ts ↔ ts = tests ++ [.copy] := by
  obtain ⟨_, _, eq, _, _, w⟩ := exact_of_check h
  rw [seen] at eq
  cases eq
  constructor
  · intro path
    obtain ⟨_, _, last, seq⟩ := suffix w path
    cases last
    simpa using seq
  · rintro rfl
    simpa using complete w .output

theorem reaches_iff (h : check graph head links order = true)
    (seen : follow links head head = some tests) (accept : Test → Bool)
    (copy : accept .copy = true) :
    Reaches (nextBy graph accept) [1] 0 ↔ tests.all accept = true := by
  rw [PlanDecision.route_iff]
  simp only [route_iff h seen, exists_eq_left, List.all_append, List.all_cons, List.all_nil, copy,
    Bool.and_true]

private theorem in_graph (w : Walk graph i order tests) (mem : t ∈ tests) :
    t ∈ graph.map Prod.snd := by
  induction w with
  | done => contradiction
  | step atNode _ ih =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact List.mem_map.mpr ⟨_, List.mem_iff_getElem?.mpr ⟨_, atNode⟩, rfl⟩
    · exact ih old

private theorem in_walk {incoming : List Nat} (w : Walk graph i order tests)
    (pos : j + 1 ∈ order) (entry : graph[j]? = some (incoming, t)) : t ∈ tests := by
  induction w with
  | done => simp at pos
  | step atNode _ ih =>
    rcases List.mem_cons.mp pos with eq | rest
    · rw [Nat.succ.inj eq, atNode] at entry
      cases entry
      exact .head _
    · exact .tail _ (ih rest)

private theorem membership (h : check graph head links order = true)
    (seen : follow links head head = some tests) (t : Test) :
    t ∈ graph.map Prod.snd ↔ t = .copy ∨ t ∈ tests := by
  obtain ⟨perm, _, eq, _, _, w⟩ := exact_of_check h
  rw [seen] at eq
  cases eq
  rw [← List.mem_reverse (as := tests), ← List.mem_cons]
  constructor
  · intro mem
    obtain ⟨⟨incoming, _⟩, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨j, lt, atJ⟩ := List.mem_iff_getElem.mp member
    exact in_walk w (perm.mem_iff.mpr (List.mem_range.mpr (Nat.succ_lt_succ lt)))
      ((List.getElem?_eq_getElem lt).trans (congrArg some atJ))
  · exact in_graph w

theorem release_iff (h : check graph head links order = true)
    (seen : follow links head head = some tests) (origin : Nat) :
    NeedsRelease origin (graph.map Prod.snd) ↔ NeedsRelease origin tests := by
  constructor
  · rintro ⟨t, mem, restriction⟩
    rcases (membership h seen t).mp mem with rfl | old
    · simp [PlanDecision.Restricted] at restriction
    · exact ⟨_, old, restriction⟩
  · rintro ⟨t, mem, restriction⟩
    exact ⟨t, (membership h seen t).mpr (.inr mem), restriction⟩

theorem direct_iff (h : check graph head links order = true)
    (seen : follow links head head = some tests) (origin : Nat) :
    (∃ ts, Route graph 0 ts ∧ Direct origin ts) ↔ Direct origin tests := by
  simp [route_iff h seen, Direct]

variable {origin shown : Nat} {pure conditional release : Bool}

/-- A checked chain label has the same specification as the individual
graph's label, including the whole-graph release condition. -/
theorem decision (h : check graph head links order = true)
    (observed : PlanDecision.checkChain head links origin pure conditional release shown = true) :
    PlanDecision.Decision (∃ ts, Route graph 0 ts ∧ Direct origin ts)
      (NeedsRelease origin (graph.map Prod.snd)) pure conditional release shown := by
  obtain ⟨ts, chain, result⟩ := PlanDecision.chain_exact observed
  have seen := PlanDecision.follow_of_chain ((chain ts).mpr rfl) head (Nat.le_refl _)
  rw [direct_iff h seen, release_iff h seen]
  exact result

open PlanSurvival (Mark Passes Visible)
variable {mark : Mark} {uses forwards : List Nat} {survives : Bool}

/-- Activation of an arbitrary signed request is equivalent to the
passing-path condition on the individually projected graph. -/
theorem activation (h : check graph head links order = true)
    (observed : PlanSurvival.checkChain head links mark uses forwards survives = true) :
    survives = true ↔ ∃ ts, Route graph 0 ts ∧
      ∀ t ∈ ts, Passes mark (Visible mark) uses forwards t := by
  obtain ⟨_, tests, seen, _⟩ := exact_of_check h
  simp only [PlanSurvival.checkChain, seen, beq_iff_eq] at observed
  rw [observed, ← reaches_iff h seen _ rfl, PlanDecision.route_iff]
  simp only [List.all_eq_true, PlanSurvival.pass_iff]

/-- Comparing two observations does not require rerunning the graph
search in chain order. The passing search may stop at the first failure. -/
theorem decision_agree {search : List Nat} {c r : Bool} {s : Nat}
    (h : check graph head links order = true)
    (batch : PlanDecision.checkChain head links origin pure conditional release shown = true)
    (individual : PlanDecision.checkGraph graph search origin pure c r s = true) :
    conditional = c ∧ release = r ∧ shown = s := by
  have b := decision h batch
  have g := PlanDecision.graph_exact individual
  have sameC := Bool.eq_iff_iff.mpr (b.conditional_iff.trans g.conditional_iff.symm)
  have sameR := Bool.eq_iff_iff.mpr (b.release_iff.trans g.release_iff.symm)
  refine ⟨sameC, sameR, ?_⟩
  have omitted := b.omitted.trans g.omitted.symm
  have bare := b.bare.trans g.bare.symm
  have left := b.bounded
  have right := g.bounded
  omega

theorem activation_agree {search : List Nat} {found : Bool}
    (h : check graph head links order = true)
    (batch : PlanSurvival.checkChain head links mark uses forwards survives = true)
    (individual : PlanSurvival.checkGraph graph search mark uses forwards found = true) :
    survives = found :=
  Bool.eq_iff_iff.mpr ((activation h batch).trans (PlanSurvival.graph_exact individual).symm)

end Yulang.PlanChain
