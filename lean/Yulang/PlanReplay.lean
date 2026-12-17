import Yulang.PlanContraction
import Yulang.PlanSelection
import Yulang.PlanSurvival

/-!
Connect the reverse slice, transfer selection and graph contraction. Both
the direct-path test used by the printer and the operation-specific test
used by activation refer to the same graph. The row table, consumer and
handler lookups, and (for a concrete operation) the set of eligible sites
are inputs to this check.
-/
namespace Yulang.PlanReplay

open PlanDecision (Graph Test)
open PlanSelection (Mask Candidate)
open BoundaryCut (Rows row)

structure Source where
  rows : Rows
  sources : List Nat
  to : Nat
  region : List Nat
  eligible : Option (List Nat)
  candidates : List Candidate
  mask : Mask
  required : Bool

structure Projected where
  cuts : List Nat
  visits : List (List Nat)
  graph : Graph

def eligible (s : Source) (i : Nat) : Bool :=
  s.eligible.all fun allowed => allowed.contains i

def check (s : Source) (p : Option Projected) : Bool :=
  ReachCertificate.check (row s.rows) [s.to] s.region &&
  s.candidates.map Prod.fst == s.region.filter (eligible s) &&
  PlanSelection.check s.candidates s.mask s.required s.sources s.to
    (p.map fun a => (a.cuts, a.graph.map Prod.snd)) &&
  p.all (fun a => PlanContraction.check s.rows s.sources s.to a.cuts a.visits
    (a.graph.map Prod.fst))

variable {s : Source} {p : Option Projected} {a : Projected}

theorem candidates (h : check s p = true) (i : Nat) :
    i ∈ s.candidates.map Prod.fst ↔
      ReachCertificate.Reaches (row s.rows) [s.to] i ∧ eligible s i = true := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at h
  rw [h.1.1.2, List.mem_filter, ReachCertificate.exact_of_check h.1.1.1]

theorem absent (h : check s p = true) :
    p = none ↔ s.required = true ∧ ¬PlanSelection.Dynamic s.candidates := by
  simp only [check, Bool.and_eq_true_iff] at h
  simpa using PlanSelection.none_of_check h.1.2

theorem transfer (h : check s (some a) = true) (i : Nat) (t : Test) :
    (∃ n : Nat, a.cuts[n]? = some i ∧ (a.graph.map Prod.snd)[n + 1]? = some t) ↔
      PlanSelection.Selected s.candidates s.mask s.sources s.to i t := by
  simp only [check, Bool.and_eq_true_iff, Option.map_some] at h
  exact PlanSelection.test_iff h.1.2 i t

def permits (a : Projected) (accept : Test → Bool) : Nat → Bool
  | 0 => false
  | i+1 => (a.graph[i]?).any fun node => accept node.2

def Path (s : Source) (a : Projected) (accept : Test → Bool) : Prop :=
  PlanContraction.Raw s.rows s.sources (s.to :: a.cuts)
    (fun j => permits a accept j = true) s.to

/-- The original graph suffices for every later assignment to tests. -/
theorem paths (h : check s (some a) = true) (accept : Test → Bool) :
    ReachCertificate.Reaches (PlanDecision.nextBy a.graph accept) [1] 0 ↔ Path s a accept := by
  have contract : PlanContraction.check s.rows s.sources s.to a.cuts a.visits
      (a.graph.map Prod.fst) = true := (Bool.and_eq_true_iff.mp h).2
  have same : PlanDecision.nextBy a.graph accept =
      PlanContraction.follow (a.graph.map Prod.fst) (permits a accept) := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [PlanDecision.nextBy, PlanContraction.follow, permits, PlanContraction.predecessors,
        List.getElem?_map]
      cases a.graph[i]? <;> rfl
  rw [same]
  exact PlanContraction.reaches_of_check contract _

theorem display {order : List Nat} {origin shown : Nat} {pure conditional release : Bool}
    (h : check s (some a) = true)
    (d : PlanDecision.checkGraph a.graph order origin pure conditional release shown = true) :
    PlanDecision.Decision (Path s a (PlanDecision.pass origin))
      (PlanDecision.NeedsRelease origin (a.graph.map Prod.snd)) pure conditional release shown := by
  have printed := PlanDecision.graph_exact d
  have direct := (PlanDecision.graph_reaches d).trans (paths h (PlanDecision.pass origin))
  have same : (∃ tests, PlanDecision.Route a.graph 0 tests ∧ PlanDecision.Direct origin tests) ↔
      Path s a (PlanDecision.pass origin) := by
    rw [← direct]
    simpa using not_congr printed.conditional_iff.symm
  simpa only [same] using printed

theorem activation {order uses forwards : List Nat} {m : PlanSurvival.Mark} {survives : Bool}
    (h : check s (some a) = true)
    (d : PlanSurvival.checkGraph a.graph order m uses forwards survives = true) :
    survives = true ↔ Path s a (PlanSurvival.pass m uses forwards) :=
  (PlanSurvival.graph_reaches d).trans (paths h _)

end Yulang.PlanReplay
