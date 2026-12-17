import Yulang.FormalRoutes

/-!
Contraction at the end of Graph::project_region, after selecting the tests.
Raw rows and the plan both list predecessors. In the plan 0 merges all
inputs, 1 starts the walk, and each test gets the following number in turn.
A visit starts with the raw predecessors, so even an output which is also
an input needs a nonempty path back to an input.
-/
namespace Yulang.PlanContraction

open BoundaryCut (Rows row)
open FormalRoutes (Segment)
open SchemeRow (Path Edge)
open ReachCertificate (Reaches)

abbrev Table := List (List Nat)

/-- An input takes priority over the output on arrival. Distinct inputs
can yield repeated occurrences of 0 in a single incoming list. -/
def arrival (sources nodes : List Nat) (x : Nat) : Option Nat :=
  if sources.contains x then some 0
  else if nodes.contains x then some (nodes.idxOf x + 1) else none

def predecessors (incoming : Table) : Nat → List Nat
  | 0 => []
  | n + 1 => incoming[n]?.getD []

private def scans (rows : Rows) (sources nodes : List Nat) :
    List Nat → Table → Table → Bool
  | [], [], [] => true
  | x :: xs, seen :: visits, edges :: incoming =>
    ReachCertificate.check (BoundaryCut.cut rows (sources ++ nodes) true) (row rows x) seen &&
    edges == seen.filterMap (arrival sources nodes) &&
    scans rows sources nodes xs visits incoming
  | _, _, _ => false

/-- Visit orders and incoming lists are both in the order of to :: cuts.
The retained tests are sorted and disjoint from the two endpoints. -/
def check (rows : Rows) (sources : List Nat) (to : Nat) (cuts : List Nat)
    (visits incoming : Table) : Bool :=
  decide (cuts.Pairwise (· < ·)) &&
  cuts.all (fun x => x != to && !sources.contains x) &&
  scans rows sources (to :: cuts) (to :: cuts) visits incoming

variable {rows : Rows} {sources nodes cuts : List Nat} {to i j k n x : Nat}
    {visits incoming : Table}

private theorem scans_exact {xs : List Nat}
    (h : scans rows sources nodes xs visits incoming = true) :
    visits.length = xs.length ∧ incoming.length = xs.length ∧
    ∀ n x : Nat, xs[n]? = some x → ∃ seen, visits[n]? = some seen ∧
      ReachCertificate.check (BoundaryCut.cut rows (sources ++ nodes) true)
        (row rows x) seen = true ∧
      incoming[n]? = some (seen.filterMap (arrival sources nodes)) := by
  induction xs generalizing visits incoming with
  | nil =>
    cases visits <;> cases incoming <;> simp_all [scans]
  | cons y ys ih =>
    cases visits <;> cases incoming <;> simp only [scans, Bool.and_eq_true_iff,
      beq_iff_eq] at h <;> try contradiction
    obtain ⟨⟨ok, rfl⟩, tail⟩ := h
    obtain ⟨len₁, len₂, rest⟩ := ih tail
    refine ⟨by simp [len₁], by simp [len₂], ?_⟩
    rintro (_ | n) x atX
    · cases atX
      exact ⟨_, rfl, ok, rfl⟩
    · exact rest n x atX

private theorem segment_iff {stops : List Nat} :
    Reaches (BoundaryCut.cut rows stops true) (row rows j) i ↔ Segment rows stops i j := by
  constructor
  · intro reach
    induction reach with
    | seed mem => exact .edge mem
    | step _ mem ih =>
      simp only [BoundaryCut.mem_cut, Bool.true_eq_false, false_or] at mem
      exact .step mem.2 mem.1 ih
  · intro seg
    induction seg with
    | edge e => exact .seed e
    | step e outside _ ih => exact .step ih (BoundaryCut.mem_cut.mpr ⟨.inr outside, e⟩)

theorem shape_of_check (h : check rows sources to cuts visits incoming = true) :
    (to :: cuts).Nodup ∧ cuts.Pairwise (· < ·) ∧ (∀ x ∈ cuts, x ∉ sources) ∧
    visits.length = cuts.length + 1 ∧ incoming.length = cuts.length + 1 := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨sorted, fresh⟩, ok⟩ := h
  obtain ⟨len₁, len₂, _⟩ := scans_exact ok
  exact ⟨List.nodup_cons.mpr ⟨fun mem => (fresh to mem).1 rfl, sorted.imp Nat.ne_of_lt⟩,
    sorted, fun x mem => (fresh x mem).2, len₁, len₂⟩

/-- Visits are unique raw rows, including the first stop on each path.
The incoming list preserves order and multiplicity after numbering. -/
theorem visits_of_check (h : check rows sources to cuts visits incoming = true)
    (atX : (to :: cuts)[n]? = some x) :
    ∃ seen, visits[n]? = some seen ∧ seen.Nodup ∧
      (∀ i, i ∈ seen ↔ Segment rows (sources ++ (to :: cuts)) i x) ∧
      incoming[n]? = some (seen.filterMap (arrival sources (to :: cuts))) := by
  obtain ⟨seen, pos, ok, out⟩ :=
    (scans_exact (Bool.and_eq_true_iff.mp h).2).2.2 n x atX
  exact ⟨seen, pos, ReachCertificate.nodup_of_check ok,
    fun i => (ReachCertificate.exact_of_check ok i).trans segment_iff, out⟩

/-- Every projected edge is a nonempty segment without an interior test,
input or output, and all such segments ending at a numbered row are covered. -/
def Exact (rows : Rows) (sources nodes : List Nat) (incoming : Table) : Prop :=
  ∀ n x : Nat, nodes[n]? = some x → ∀ i, i ∈ predecessors incoming (n + 1) ↔
    ∃ y, Segment rows (sources ++ nodes) y x ∧ arrival sources nodes y = some i

theorem exact_of_check (h : check rows sources to cuts visits incoming = true) :
    Exact rows sources (to :: cuts) incoming := by
  intro n x atX i
  obtain ⟨_, _, _, seen, edges⟩ := visits_of_check h atX
  simp only [predecessors, edges, Option.getD_some, List.mem_filterMap, seen]

/-- Both relations are written upstream to downstream, as in SchemeRow.Edge.
The reverse walk tests a node on *departure*, hence the second endpoint. -/
def RawEdge (rows : Rows) (nodes : List Nat) (pass : Nat → Prop) (i j : Nat) : Prop :=
  Edge rows i j ∧ ∀ n : Nat, nodes[n]? = some j → pass (n + 1)

def PlanEdge (incoming : Table) (pass : Nat → Prop) (i j : Nat) : Prop :=
  i ∈ predecessors incoming j ∧ pass j

def Plan (incoming : Table) (pass : Nat → Prop) : Prop :=
  Path (PlanEdge incoming pass) 0 1

/-- At least one edge must be traversed, even when x is itself an input. -/
def Raw (rows : Rows) (sources nodes : List Nat) (pass : Nat → Prop) (x : Nat) : Prop :=
  ∃ s ∈ sources, ∃ i, Path (RawEdge rows nodes pass) s i ∧ RawEdge rows nodes pass i x

variable {pass : Nat → Prop} {edge : Nat → Nat → Prop}

private theorem append (p : Path edge i j) (e : edge j k) : Path edge i k := by
  induction p with
  | refl => exact .step e (.refl _)
  | step link _ ih => exact .step link (ih e)

private theorem propagate {P : Nat → Prop}
    (extend : ∀ {i j}, P i → edge i j → P j) (p : Path edge i j) (start : P i) : P j := by
  induction p with
  | refl => exact start
  | step e _ ih => exact ih (extend start e)

private theorem index_of (nd : nodes.Nodup) (atX : nodes[n]? = some x) :
    nodes.idxOf x = n := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atX
  exact eq ▸ nd.idxOf_getElem n lt

/-- At 0 the plan has reached some input. A positive number uniquely
decodes to the corresponding node, which cannot itself be an input. -/
theorem arrival_iff (nd : nodes.Nodup) :
    arrival sources nodes x = some i ↔
      (x ∈ sources ∧ i = 0) ∨
      (x ∉ sources ∧ ∃ n : Nat, nodes[n]? = some x ∧ i = n + 1) := by
  by_cases src : x ∈ sources
  · simp [arrival, src, eq_comm]
  simp only [arrival, List.contains_iff_mem, src, ↓reduceIte, false_and, not_false_eq_true,
    true_and, false_or]
  constructor
  · split
    · next mem =>
      intro eq
      have lt := List.idxOf_lt_length_iff.mpr mem
      exact ⟨_, by rw [List.getElem?_eq_getElem lt, List.getElem_idxOf lt],
        (Option.some.inj eq).symm⟩
    · simp
  · rintro ⟨n, atX, rfl⟩
    rw [ite_eq_left (List.mem_iff_getElem?.mpr ⟨n, atX⟩), index_of nd atX]

private theorem expand_segment {a : Nat} {stops : List Nat}
    (sub : ∀ j ∈ nodes, j ∈ stops) (seg : Segment rows stops a x)
    (allowed : ∀ m : Nat, nodes[m]? = some x → pass (m + 1))
    (before : ∃ s ∈ sources, Path (RawEdge rows nodes pass) s a) :
    Raw rows sources nodes pass x := by
  induction seg with
  | edge e =>
    obtain ⟨s, src, path⟩ := before
    exact ⟨s, src, _, path, e, allowed⟩
  | step e internal _ ih =>
    obtain ⟨s, src, path⟩ := before
    refine ih allowed ⟨s, src, append path ⟨e, ?_⟩⟩
    intro m atM
    exact False.elim (internal (sub _ (List.mem_iff_getElem?.mpr ⟨m, atM⟩)))

private def Expanded (rows : Rows) (sources nodes : List Nat) (pass : Nat → Prop) (j : Nat) :=
  ∀ n x : Nat, j = n + 1 → nodes[n]? = some x → Raw rows sources nodes pass x

private theorem expand (nd : nodes.Nodup) (exactEdges : Exact rows sources nodes incoming)
    (p : Path (PlanEdge incoming pass) 0 j) : Expanded rows sources nodes pass j := by
  refine propagate (P := Expanded rows sources nodes pass) ?_ p ?_
  · rintro i _ ih ⟨edge, test⟩ n x rfl atX
    obtain ⟨a, seg, label⟩ := (exactEdges n x atX i).mp edge
    refine expand_segment (fun _ mem => List.mem_append_right _ mem) seg ?_ ?_
    · intro m atM
      rw [← index_of nd atM, index_of nd atX]
      exact test
    · rcases (arrival_iff nd).mp label with ⟨src, _⟩ | ⟨_, m, atM, eq⟩
      · exact ⟨a, src, .refl _⟩
      · obtain ⟨s, src, _, path, last⟩ := ih m a eq atM
        exact ⟨s, src, append path last⟩
  · intro _ _ eq
    contradiction

private theorem extend_segment {stops : List Nat} (seg : Segment rows stops i j)
    (outside : j ∉ stops) (last : Edge rows j k) : Segment rows stops i k := by
  induction seg with
  | edge e => exact .step e outside (.edge last)
  | step e fresh _ ih => exact .step e fresh (ih outside last)

/-- From an input up to i, keep the contracted path up to the last
numbered row and the segment still open after it. -/
private def Partial (rows : Rows) (sources nodes : List Nat)
    (incoming : Table) (pass : Nat → Prop) (i : Nat) : Prop :=
  ∃ a k, arrival sources nodes a = some k ∧ Path (PlanEdge incoming pass) 0 k ∧
    (a = i ∨ (Segment rows (sources ++ nodes) a i ∧ i ∉ sources ++ nodes))

private theorem start (src : i ∈ sources) : Partial rows sources nodes incoming pass i :=
  ⟨i, 0, by simp [arrival, src], .refl _, .inl rfl⟩

private theorem advance (path : Partial rows sources nodes incoming pass i)
    (e : Edge rows i x) :
    ∃ a k, arrival sources nodes a = some k ∧ Path (PlanEdge incoming pass) 0 k ∧
      Segment rows (sources ++ nodes) a x := by
  obtain ⟨a, k, label, p, tail⟩ := path
  refine ⟨a, k, label, p, ?_⟩
  rcases tail with rfl | ⟨seg, outside⟩
  · exact .edge e
  · exact extend_segment seg outside e

private theorem close (exactEdges : Exact rows sources nodes incoming)
    (path : Partial rows sources nodes incoming pass i) (e : RawEdge rows nodes pass i x)
    (atX : nodes[n]? = some x) : Path (PlanEdge incoming pass) 0 (n + 1) := by
  obtain ⟨a, k, label, p, seg⟩ := advance path e.1
  exact append p ⟨(exactEdges n x atX k).mpr ⟨a, seg, label⟩, e.2 _ atX⟩

private theorem contract (nd : nodes.Nodup) (exactEdges : Exact rows sources nodes incoming)
    (raw : Raw rows sources nodes pass x) (atX : nodes[n]? = some x) :
    Path (PlanEdge incoming pass) 0 (n + 1) := by
  obtain ⟨s, src, i, path, last⟩ := raw
  refine close exactEdges (propagate ?_ path (start src)) last atX
  intro j y partialPath e
  by_cases srcY : y ∈ sources
  · exact start srcY
  by_cases nodeY : y ∈ nodes
  · obtain ⟨m, atY⟩ := List.mem_iff_getElem?.mp nodeY
    exact ⟨y, m + 1, (arrival_iff nd).mpr (.inr ⟨srcY, m, atY, rfl⟩),
      close exactEdges partialPath e atY, .inl rfl⟩
  · obtain ⟨a, k, label, p, seg⟩ := advance partialPath e.1
    exact ⟨a, k, label, p, .inr ⟨seg, by simp [srcY, nodeY]⟩⟩

/-- The same contraction works for every assignment of tests, at every
numbered start. A back edge to an output which is also an input ends at 0
while the initial departure from that output still tests node 1. -/
theorem contraction_iff (nd : nodes.Nodup) (exactEdges : Exact rows sources nodes incoming)
    (pass : Nat → Prop) (atX : nodes[n]? = some x) :
    Path (PlanEdge incoming pass) 0 (n + 1) ↔ Raw rows sources nodes pass x :=
  ⟨fun p => expand nd exactEdges p n x rfl atX, fun p => contract nd exactEdges p atX⟩

theorem plan_iff (h : check rows sources to cuts visits incoming = true) (pass : Nat → Prop) :
    Plan incoming pass ↔ Raw rows sources (to :: cuts) pass to :=
  contraction_iff (shape_of_check h).1 (exact_of_check h) pass (n := 0) rfl

/-- Adjacency for GraphPlan::reaches after testing the transfer of j. -/
def follow (incoming : Table) (pass : Nat → Bool) (j : Nat) :=
  if pass j then predecessors incoming j else []

theorem reaches_iff (incoming : Table) (pass : Nat → Bool) :
    Reaches (follow incoming pass) [1] 0 ↔ Plan incoming (fun i => pass i = true) := by
  have link (i j : Nat) :
      i ∈ follow incoming pass j ↔ PlanEdge incoming (fun n => pass n = true) i j := by
    cases h : pass j <;> simp [follow, h, PlanEdge]
  suffices ∀ i j, Reaches (follow incoming pass) [j] i ↔
      Path (PlanEdge incoming (fun n => pass n = true)) i j from this 0 1
  intro i j
  constructor
  · intro p
    induction p with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact .refl _
    | step _ e ih => exact .step ((link _ _).mp e) ih
  · intro p
    induction p with
    | refl => exact .seed (by simp)
    | step e _ ih => exact .step ih ((link _ _).mpr e)

theorem reaches_of_check (h : check rows sources to cuts visits incoming = true)
    (pass : Nat → Bool) :
    Reaches (follow incoming pass) [1] 0 ↔
      Raw rows sources (to :: cuts) (fun i => pass i = true) to :=
  (reaches_iff incoming pass).trans (plan_iff h _)

end Yulang.PlanContraction
