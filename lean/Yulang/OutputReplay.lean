import Yulang.PendingOutputs
import Yulang.SccKernelReach
import Yulang.RowScan

/-!
# Check open evidence reads made by the Rust compiler

The wire image records the predecessor lists *before* the read, with
cap producers marked at their introduction. The check does not consume
the Rust visit order or the Rust table of alternative lower endpoints.
Names of operations have already been removed. An operation key is
`2^64 * parent + operation`.
-/

namespace Yulang.UnifiedInference.OutputReplay

open Fresh (Base)
open SccProjection (Graph Bounded next)
open SccProjection.Region (Lower)
open AssociatedBounds (Query atom Fixed Capped)
open AssociatedBounds.Wave (Completion)

structure Port where
  lower : Lower
  premise : Option Base
  waiting : Bool
  annotated : Bool
  rigid : Bool

structure Snapshot where
  edges : Graph
  start : Nat
  ports : Array Port

def Snapshot.port (s : Snapshot) (i : Nat) :=
  s.ports[i]?.getD ⟨Lower.empty, none, false, false, false⟩

def Snapshot.query (s : Snapshot) : Query Nat :=
  ⟨s.edges, s.start, fun i =>
      if (s.port i).premise.isSome then .child i else .fixed (s.port i).lower,
    fun i => (s.port i).premise.getD .int⟩

/-- Rigid sources can be keys by identity. They cannot supply concrete
scalar evidence to an equality or bound check. -/
def Snapshot.pending (s : Snapshot) (i : Nat) :=
  let p := s.port i
  p.rigid || (p.waiting && !p.annotated)

structure Read where
  blocked : Bool
  greatest : Lower
  exact : Option Lower
  deriving DecidableEq

def replay (s : Snapshot) : Read :=
  let pair := AssociatedBounds.Wave.checked s.query s.pending
  ⟨pair.1, pair.2.greatest, pair.2.exact⟩

open SccProjection (Path)
open SccProjection.Components (edges mem_edges)
open AssociatedBounds (Range)

/-- Kernel reduction cannot execute the hash set in Region.visit. The
checker instead closes the listed edges using a natural-number mask and
accumulates both endpoints unconditionally, in increasing port order. -/
private def ports (q : Query Nat) : List Nat :=
  let mask := SccProjection.Kernel.close q.graph.size (edges q.graph) [q.start]
  (List.range q.graph.size).filter mask.testBit

private theorem ports_iff {q : Query Nat} (ok : Bounded q.graph)
    (inside : q.start < q.graph.size) (i : Nat) :
    i ∈ ports q ↔ Path q.graph q.start i := by
  have hit := SccProjection.Kernel.close_iff ok (es := edges q.graph)
    (fun _ _ => mem_edges) [q.start] i
  simp [ports, hit, and_iff_right_of_imp (fun p => Path.lt p ok inside)]

def reduced (s : Snapshot) : Read :=
  let xs := ports s.query
  let range := xs.foldl (Range.add s.query) Range.empty
  ⟨xs.any s.pending, range.greatest, range.exact⟩

/-- The independent checker also agrees on the answer when the read is
blocked, and on the absence of a unique scalar. -/
theorem reduced_eq {s : Snapshot} (ok : Bounded s.query.graph)
    (inside : s.query.start < s.query.graph.size) : reduced s = replay s := by
  have visits := ports_iff ok inside
  have direct := AssociatedBounds.from_visits visits rfl
  have fast := AssociatedBounds.summary ok inside
  have lo := Lower.equal direct.normL fast.normL fun t => (direct.lo t).trans (fast.lo t).symm
  have hi := Lower.equal direct.normH fast.normH fun t => (direct.hi t).trans (fast.hi t).symm
  have wait : (ports s.query).any s.pending =
      (SccProjection.Region.visit s.query.graph s.query.start).any s.pending := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, visits, (SccProjection.Region.correct ok inside).exact]
  have greatest : (AssociatedBounds.Lazy.read s.query).greatest =
      (AssociatedBounds.scan s.query).greatest :=
    congrArg Range.greatest (AssociatedBounds.Lazy.same s.query)
  simp only [reduced, replay, AssociatedBounds.Wave.separate, wait, greatest,
    AssociatedBounds.Lazy.exact_eq, AssociatedBounds.Lazy.same, Range.exact, lo, hi]

def check (s : Snapshot) (r : Read) : Bool :=
  decide (s.start < s.edges.size) && decide (s.ports.size = s.edges.size) &&
    s.edges.toList.all (fun l => l.all fun i => decide (i < s.edges.size)) &&
    s.ports.toList.all (fun p => p.premise.all fun b => decide (p.lower = atom b)) &&
    decide (reduced s = r)

variable {s : Snapshot} {r : Read}

private theorem valid (ok : check s r) :
    Bounded s.query.graph ∧ s.query.start < s.query.graph.size ∧ replay s = r := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Array.all_toList,
    Array.all_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨inside, _⟩, edges⟩, _⟩, eq⟩ := ok
  have bound : Bounded s.edges := by
    intro i j hj
    have hi := SccProjection.source_lt hj
    apply edges i hi j
    simpa [next, hi] using hj
  exact ⟨bound, inside, (reduced_eq (s := s) bound inside).symm.trans eq⟩

theorem selects (ok : check s r) (b : Base) :
    (r.blocked = false ∧ r.exact = some (atom b)) ↔
      ∀ t, Completion s.pending s.query t → Fixed t b := by
  obtain ⟨valid, inside, rfl⟩ := valid ok
  exact AssociatedBounds.Wave.fixed_iff valid inside b

theorem permits (ok : check s r) (b : Base) :
    (r.blocked = false ∧ r.greatest.join (atom b) = atom b) ↔
      ∀ t, Completion s.pending s.query t → Capped t b := by
  obtain ⟨valid, inside, rfl⟩ := valid ok
  exact AssociatedBounds.Wave.capped_iff valid inside b

namespace Rows

open AssociatedRows
abbrev Slot := Nat × Nat
abbrev SlotRow := Term Slot
abbrev Limits := List (Slot × Keys)

private def sorted (xs : Keys) := decide (xs.Pairwise (· < ·))
private def good : SlotRow → Bool
  | .fixed xs => sorted xs
  | .child _ => true

theorem canonical {x : SlotRow} (hx : good x) : Canonical x := by
  cases x <;> simp_all [good, sorted, Canonical, Sorted]

def equal (caps : Limits) (x y : SlotRow) (v : Bool) :=
  good x && good y && decide (agrees (fun i => caps.lookup i) x y = v)

theorem equal_checked {caps : Limits} {x y : SlotRow} {v : Bool} (ok : equal caps x y v) :
    v ↔ Same (fun i => caps.lookup i) x y := by
  simp only [equal, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [← ok.2]
  exact agrees_iff (canonical ok.1.1) (canonical ok.1.2)

def included (xs ys : Keys) (v : Bool) :=
  sorted xs && sorted ys && decide ((scan xs ys).covered = v)

theorem included_checked {xs ys : Keys} {v : Bool} (ok : included xs ys v) : v ↔ xs ⊆ ys := by
  simp only [included, sorted, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [← ok.2]
  exact coverage ok.1.1 ok.1.2

def intersection (xs ys result : Keys) :=
  sorted xs && sorted ys && decide ((scan xs ys).common = result)

theorem intersection_checked {xs ys result : Keys} (ok : intersection xs ys result) (zs : Keys) :
    zs ⊆ result ↔ zs ⊆ xs ∧ zs ⊆ ys := by
  simp only [intersection, sorted, Bool.and_eq_true, decide_eq_true_eq] at ok
  rw [← ok.2]
  exact intersect ok.1.1 ok.1.2 _

end Rows
end Yulang.UnifiedInference.OutputReplay
