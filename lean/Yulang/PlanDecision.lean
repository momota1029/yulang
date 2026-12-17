import Yulang.ReachCertificate

/-!
§7.3, the Return branch of row_items before rendering and deduplication.
A direct route has no consumer other than the origin. Removal tests do not
count as consumers. Release examines the entire graph, but only the selected
suffix of a shared chain. A question mark makes no claim of an occurrence.
-/
namespace Yulang.PlanDecision

inductive Test where
  | copy
  | remove (keys : List (Nat × Nat))
  | consume (receiver : Nat) (grant : Option (List Nat))

abbrev Graph := List (List Nat × Test)
abbrev Links := List (Nat × Test)

def pass (origin : Nat) : Test → Bool
  | .consume receiver _ => receiver == origin
  | _ => true

private def needs (origin : Nat) : Test → Bool
  | .consume receiver (some _) => receiver != origin
  | _ => false

/-- 0 omits the tail, 1 prints it bare, and 2 appends a question mark. -/
private def label (pure conditional release : Bool) : Nat :=
  if pure then 0 else if !conditional then 1 else if release then 2 else 0

def checkNone (pure : Bool) (shown : Nat) : Bool :=
  shown == label pure false false

def nextBy (graph : Graph) (accept : Test → Bool) : Nat → List Nat
  | 0 => []
  | i + 1 =>
    match graph[i]? with
    | some (incoming, t) => if accept t then incoming else []
    | none => []

/-- Graph node 1 is the output. A successful search ends at the input 0.
A negative search must close every passing predecessor edge. -/
def checkSearch (graph : Graph) (order : List Nat) (accept : Test → Bool) (found : Bool) : Bool :=
  let step := nextBy graph accept
  let trace := if found then
      ReachCertificate.sound step [1] order && order.getLast? == some 0
    else
      ReachCertificate.check step [1] order && !order.contains 0
  !graph.isEmpty &&
  graph.all (fun node => node.1.all fun i => decide (i ≤ graph.length)) &&
  order.all (fun i => decide (i ≤ graph.length)) && trace

def next (graph : Graph) (origin : Nat) : Nat → List Nat := nextBy graph (pass origin)

def checkGraph (graph : Graph) (order : List Nat) (origin : Nat)
    (pure conditional release : Bool) (shown : Nat) : Bool :=
  checkSearch graph order (pass origin) (!conditional) &&
  release == graph.any (fun node => needs origin node.2) &&
  shown == label pure conditional release

/-- Chain link i + 1 is stored at offset i. The head bounds the number
of steps because a selected link must point strictly backwards. -/
def follow (links : Links) : Nat → Nat → Option (List Test)
  | _, 0 => some []
  | 0, _ + 1 => none
  | fuel + 1, i + 1 =>
    match links[i]? with
    | some (j, t) => if j ≤ i then (follow links fuel j).map (t :: ·) else none
    | none => none

def checkChain (head : Nat) (links : Links) (origin : Nat)
    (pure conditional release : Bool) (shown : Nat) : Bool :=
  match follow links head head with
  | none => false
  | some tests =>
    conditional == (!tests.all (pass origin)) &&
    release == tests.any (needs origin) &&
    shown == label pure conditional release

/-- A present grant list includes Hidden (the empty list). An absent list
is Glob, for which there is no protection to release. -/
def Restricted (origin : Nat) (t : Test) : Prop :=
  ∃ receiver allowed, t = .consume receiver (some allowed) ∧ receiver ≠ origin

def Direct (origin : Nat) (tests : List Test) : Prop :=
  ∀ receiver grant, Test.consume receiver grant ∈ tests → receiver = origin

def NeedsRelease (origin : Nat) (tests : List Test) : Prop :=
  ∃ t ∈ tests, Restricted origin t

/-- Starting at the output, prepend one test for every chosen predecessor.
Finite paths may revisit graph nodes. -/
inductive Route (graph : Graph) : Nat → List Test → Prop where
  | output : Route graph 1 []
  | step {i incoming t j suffix} : Route graph (i + 1) suffix →
      graph[i]? = some (incoming, t) → j ∈ incoming → Route graph j (t :: suffix)

inductive Chain (links : Links) : Nat → List Test → Prop where
  | done : Chain links 0 []
  | step {i j t suffix} : links[i]? = some (j, t) → j ≤ i →
      Chain links j suffix → Chain links (i + 1) (t :: suffix)

structure Decision (direct required : Prop) (pure conditional release : Bool) (shown : Nat) : Prop where
  conditional_iff : conditional = true ↔ ¬direct
  release_iff : release = true ↔ required
  omitted : shown = 0 ↔ pure = true ∨ (¬direct ∧ ¬required)
  bare : shown = 1 ↔ pure = false ∧ direct
  question : shown = 2 ↔ pure = false ∧ ¬direct ∧ required
  bounded : shown ≤ 2

variable {pure conditional release : Bool} {shown origin : Nat} {graph : Graph}
    {order : List Nat} {links : Links} {head : Nat}

private theorem decision {direct required : Prop}
    (hc : conditional = false ↔ direct) (hr : release = true ↔ required)
    (hs : shown = label pure conditional release) :
    Decision direct required pure conditional release shown := by
  rw [← hc, ← hr, hs]
  constructor <;> cases pure <;> cases conditional <;> cases release <;> decide

theorem none_exact (h : checkNone pure shown = true) :
    Decision True False pure false false shown :=
  decision (by simp) (by simp) (beq_iff_eq.mp h)

/-- In the conditional case no question mark is needed exactly when
every other receiver in the release scan is Glob. -/
theorem all_glob_iff (tests : List Test) :
    ¬NeedsRelease origin tests ↔ ∀ receiver grant,
      Test.consume receiver grant ∈ tests → receiver ≠ origin → grant = none := by
  constructor
  · intro no receiver grant mem other
    cases grant with
    | none => rfl
    | some parents => exact (no ⟨_, mem, receiver, parents, rfl, other⟩).elim
  · rintro all ⟨_, mem, receiver, parents, rfl, other⟩
    cases all receiver _ mem other

private theorem needs_iff (t : Test) : needs origin t = true ↔ Restricted origin t := by
  cases t with
  | consume r grant => cases grant <;> simp [needs, Restricted]
  | _ => simp [needs, Restricted]

private theorem direct_iff (tests : List Test) :
    tests.all (pass origin) = true ↔ Direct origin tests := by
  rw [List.all_eq_true]
  constructor
  · exact fun h r grant mem => beq_iff_eq.mp (h (.consume r grant) mem)
  · intro own t mem
    cases t with
    | consume r grant => exact beq_iff_eq.mpr (own r grant mem)
    | _ => rfl

theorem route_iff {accept : Test → Bool} (i : Nat) :
    ReachCertificate.Reaches (nextBy graph accept) [1] i ↔
      ∃ tests, Route graph i tests ∧ tests.all accept = true := by
  constructor
  · intro path
    induction path with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact ⟨[], .output, rfl⟩
    | @step i j _ mem ih =>
      obtain ⟨suffix, route, ok⟩ := ih
      cases i with
      | zero => simp [nextBy] at mem
      | succ i =>
        simp only [nextBy] at mem
        split at mem
        · split at mem
          · exact ⟨_, .step route (by assumption) mem, by simp [*]⟩
          · contradiction
        · contradiction
  · rintro ⟨tests, route, ok⟩
    induction route with
    | output => exact .seed (by simp)
    | step _ atNode mem ih =>
      simp only [List.all_cons, Bool.and_eq_true_iff] at ok
      exact .step (ih ok.2) (by simp [nextBy, atNode, ok.1, mem])

variable {accept : Test → Bool} {found : Bool}

theorem search_valid (h : checkSearch graph order accept found = true) :
    graph ≠ [] ∧ ∀ node ∈ graph, ∀ i ∈ node.1, i ≤ graph.length := by
  simp only [checkSearch, Bool.and_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true,
    List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem search_reaches (h : checkSearch graph order accept found = true) :
    found = true ↔ ReachCertificate.Reaches (nextBy graph accept) [1] 0 := by
  simp only [checkSearch, Bool.and_eq_true_iff] at h
  have trace := h.2
  cases found with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true_iff, Bool.not_eq_true',
      ← Bool.not_eq_true,
      List.contains_iff_mem] at trace
    rw [← ReachCertificate.exact_of_check trace.1]
    exact iff_of_false (by decide) trace.2
  | true =>
    simp only [ite_true, Bool.and_eq_true_iff, beq_iff_eq,
      List.getLast?_eq_some_iff] at trace
    obtain ⟨seen, before, rfl⟩ := trace
    exact iff_of_true rfl (ReachCertificate.reaches_of_sound seen 0 (by simp))

theorem graph_valid (h : checkGraph graph order origin pure conditional release shown = true) :
    graph ≠ [] ∧ ∀ node ∈ graph, ∀ i ∈ node.1, i ≤ graph.length := by
  simp only [checkGraph, Bool.and_eq_true_iff] at h
  exact search_valid h.1.1

theorem graph_reaches (h : checkGraph graph order origin pure conditional release shown = true) :
    conditional = false ↔ ReachCertificate.Reaches (next graph origin) [1] 0 := by
  simp only [checkGraph, Bool.and_eq_true_iff] at h
  simpa only [Bool.not_eq_true', next] using search_reaches h.1.1

theorem graph_exact (h : checkGraph graph order origin pure conditional release shown = true) :
    Decision (∃ tests, Route graph 0 tests ∧ Direct origin tests)
      (NeedsRelease origin (graph.map Prod.snd)) pure conditional release shown := by
  have direct := (graph_reaches h).trans (route_iff (accept := pass origin) 0)
  simp only [direct_iff] at direct
  simp only [checkGraph, Bool.and_eq_true_iff, beq_iff_eq] at h
  refine decision direct ?_ h.2
  rw [h.1.2, List.any_eq_true]
  simp only [NeedsRelease, List.mem_map, needs_iff]
  constructor
  · rintro ⟨node, mem, test⟩
    exact ⟨_, ⟨node, mem, rfl⟩, test⟩
  · rintro ⟨_, ⟨node, mem, rfl⟩, test⟩
    exact ⟨node, mem, test⟩

theorem followed {fuel : Nat} {tests : List Test}
    (h : follow links fuel head = some tests) : Chain links head tests := by
  induction fuel generalizing head tests with
  | zero =>
    cases head
    · simp [follow] at h
      exact h ▸ .done
    · contradiction
  | succ fuel ih =>
    cases head with
    | zero =>
      simp [follow] at h
      exact h ▸ .done
    | succ i =>
      simp only [follow] at h
      split at h
      · split at h
        · obtain ⟨_, tail, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .step (by assumption) (by assumption) (ih tail)
        · contradiction
      · contradiction

theorem follow_of_chain {tests : List Test} (path : Chain links head tests)
    (fuel : Nat) (bound : head ≤ fuel) : follow links fuel head = some tests := by
  induction path generalizing fuel with
  | done => simp [follow]
  | step entry smaller _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [follow, entry, smaller, ih fuel (by omega)]

theorem chain_exact (h : checkChain head links origin pure conditional release shown = true) :
    ∃ tests, (∀ ts, Chain links head ts ↔ ts = tests) ∧
      Decision (Direct origin tests) (NeedsRelease origin tests) pure conditional release shown := by
  unfold checkChain at h
  cases eq : follow links head head with
  | none => simp [eq] at h
  | some tests =>
    simp only [eq, Bool.and_eq_true_iff, beq_iff_eq] at h
    refine ⟨tests, ?_, decision ?_ ?_ h.2⟩
    · intro ts
      constructor
      · intro path
        exact Option.some.inj ((follow_of_chain path head (Nat.le_refl _)).symm.trans eq)
      · rintro rfl
        exact followed eq
    · rw [h.1.1, ← direct_iff]
      simp
    · simp only [h.1.2, List.any_eq_true, needs_iff, NeedsRelease]

/-- A cyclic output disconnected from the input, plus a separate restricted
consumer. The release scan still finds the restriction. Even a complete
absence of routes is compatible with the marker for this supplied graph. -/
theorem question_without_route :
    ∃ g : Graph, checkGraph g [1] 1 false true true 2 = true ∧
      ¬∃ tests, Route g 0 tests := by
  let g : Graph := [([1], .copy), ([0], .consume 2 (some []))]
  have only {i : Nat} {ts : List Test} (r : Route g i ts) : i = 1 := by
    induction r with
    | output => rfl
    | @step n incoming t j suffix _ atNode mem ih =>
      have eq : n = 0 := by omega
      subst n
      change some ([1], Test.copy) = some (incoming, t) at atNode
      cases atNode
      simpa using mem
  refine ⟨g, by unfold g; decide +kernel, ?_⟩
  rintro ⟨ts, route⟩
  exact Nat.zero_ne_one (only route)

end Yulang.PlanDecision
