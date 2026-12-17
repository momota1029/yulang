import Yulang.PlanBypass
import Yulang.GraphReplay

/-!
Walk::bypass for a single concrete operation. Routes stop at handled keys
and consumer rows. Protected exits can forward the key past a local observer,
including the target. The sources, key and consumer set are inputs.
-/
namespace Yulang.BypassSearch

open BoundaryCut (Rows row)
open PropagationReplay (Stamp)
open ExitTable (Cell Contracts)
open SchemeRow (Key)
open PlanDecision (Graph Test nextBy)
open ReachCertificate (Reaches)

private def visit (next : Rows) (handled : List Stamp) (cells : List Cell)
    (contracts : Contracts) (key : Key) (consumers : List Nat) (i : Nat) : Bool × List Nat :=
  if handled.contains (i,key) || consumers.contains i then (false, [])
  else match PropagationReplay.skip cells contracts (i,key) with
    | some targets => (false, targets)
    | none => (true, row next i)

/-- Check first visits, including rows that were skipped. A success can
leave pending work. A failure must cover the entire reachable set. -/
def check (next : Rows) (handled : List Stamp) (cells : List Cell) (contracts : Contracts)
    (key : Key) (sources : List Nat) (to : Nat) (consumers order : List Nat)
    (direct : Bool) : Bool :=
  let read := visit next handled cells contracts key consumers
  let step := fun i => (read i).2
  if direct then
    ReachCertificate.sound step sources order && order.getLast? == some to && (read to).1
  else
    ReachCertificate.check step sources order && !(order.contains to && (read to).1)

def checkPass (p : ProjectedFlow.Pass) (key : Key) (sources : List Nat) (to : Nat)
    (consumers order : List Nat) (direct : Bool) : Bool :=
  check p.next p.handled p.cells p.contracts key sources to consumers order direct

def Direct (next : Rows) (handled : List Stamp) (cells : List Cell) (contracts : Contracts)
    (key : Key) (sources : List Nat) (to : Nat) (consumers : List Nat) : Prop :=
  (∃ src ∈ sources, RemovedKeys.Path (fun i j =>
    i ∉ consumers ∧ RemovedKeys.Edge next handled cells contracts key i j) src to) ∧
  to ∉ consumers ∧ RemovedKeys.Visible handled cells contracts key to

variable {next : Rows} {handled : List Stamp} {cells : List Cell} {contracts : Contracts}
    {key : Key} {sources consumers order : List Nat} {to : Nat} {direct : Bool}

private theorem visit_spec (i : Nat) :
    ((visit next handled cells contracts key consumers i).1 = true ↔
      i ∉ consumers ∧ RemovedKeys.Visible handled cells contracts key i) ∧
    (∀ j, j ∈ (visit next handled cells contracts key consumers i).2 ↔
      i ∉ consumers ∧ RemovedKeys.Edge next handled cells contracts key i j) := by
  by_cases blocked : i ∈ consumers
  · simp [visit, blocked]
  by_cases caught : (i,key) ∈ handled
  · simp [visit, RemovedKeys.Edge, RemovedKeys.Visible, caught]
  cases cell : cells.lookup i with
  | none =>
    simp [visit, PropagationReplay.skip, RemovedKeys.Edge, RemovedKeys.Visible, blocked, caught, cell]
  | some pair =>
    obtain ⟨targets, outer⟩ := pair
    have permitted : (ExitTable.grant contracts key.1 (!outer.isEmpty) i &&
        outer.all (ExitTable.grant contracts key.1 false)) = true ↔
        ExitTable.Permitted contracts i key.1 outer := by
      simp [ExitTable.Permitted, ExitTable.grant_iff, List.all_eq_true]
    by_cases pass : ExitTable.Permitted contracts i key.1 outer <;>
      simp [visit, PropagationReplay.skip, RemovedKeys.Edge, RemovedKeys.Visible, blocked, caught,
        cell, permitted, pass, and_assoc, -Bool.and_eq_true]

private theorem path_iff (i : Nat) :
    Reaches (fun j => (visit next handled cells contracts key consumers j).2) sources i ↔
    ∃ src ∈ sources, RemovedKeys.Path (fun j k =>
      j ∉ consumers ∧ RemovedKeys.Edge next handled cells contracts key j k) src i := by
  constructor
  · intro visited
    induction visited with
    | seed mem => exact ⟨_, mem, .start⟩
    | step _ mem ih =>
      obtain ⟨src, source, path⟩ := ih
      exact ⟨src, source, .step path (((visit_spec _).2 _).mp mem)⟩
  · rintro ⟨src, source, path⟩
    induction path with
    | start => exact .seed source
    | step _ edge ih => exact .step ih (((visit_spec _).2 _).mpr edge)

theorem exact_of_check
    (h : check next handled cells contracts key sources to consumers order direct = true) :
    direct = true ↔ Direct next handled cells contracts key sources to consumers := by
  unfold Direct
  rw [← path_iff, ← (visit_spec (next := next) to).1]
  cases direct with
  | true =>
    simp only [check, ite_true, Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨seen, last⟩, visible⟩ := h
    obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact iff_of_true rfl ⟨ReachCertificate.reaches_of_sound seen to (by simp), visible⟩
  | false =>
    simp only [check, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem] at h
    rw [← ReachCertificate.exact_of_check h.1]
    exact iff_of_false Bool.false_ne_true h.2

variable {before after : Graph}

theorem reaches_iff
    (h : check next handled cells contracts key sources to consumers order direct = true)
    (added : PlanBypass.check direct before after = true)
    (accept : Test → Bool) (copy : accept .copy = true) :
    Reaches (nextBy after accept) [1] 0 ↔
      Direct next handled cells contracts key sources to consumers ∨
      Reaches (nextBy before accept) [1] 0 := by
  rw [PlanBypass.reaches_iff added accept copy, exact_of_check h]

/-- Original row inclusions and final writes. Conversion edges of a
propagation pass are unavailable to a fixed-key walk. -/
def Raw (p : ProjectedFlow.Pass) (key : Key) (sources : List Nat) (to : Nat)
    (consumers : List Nat) : Prop :=
  (∃ src ∈ sources, RemovedKeys.Path (fun i j => i ∉ consumers ∧
    PropagationReplay.Edge p.incoming p.handled [] p.writes p.contracts (i,key) (j,key)) src to) ∧
  to ∉ consumers ∧ PropagationReplay.Exposed p.writes p.contracts p.handled (to,key)

variable {p : ProjectedFlow.Pass} {b : GraphReplay.Boundaries} {views : List ProjectedFlow.View}

theorem replay_iff (graph : GraphReplay.check p b views = true)
    (h : checkPass p key sources to consumers order direct = true) :
    direct = true ↔ Raw p key sources to consumers := by
  have projected := (GraphReplay.boundary_of_check graph).2.2
  have trans := (ProjectedFlow.pass_of_check projected).1
  have table : ExitTable.check p.writes p.cells = true := by
    simp only [ProjectedFlow.check, ProjectedFlow.verifyPass, PropagationReplay.check,
      Bool.and_eq_true] at projected
    exact projected.1.2.1.1.1.1
  have shown (i : Nat) : RemovedKeys.Visible p.handled p.cells p.contracts key i ↔
      PropagationReplay.Exposed p.writes p.contracts p.handled (i,key) := by
    simp only [RemovedKeys.Visible, PropagationReplay.Exposed, ExitTable.lookup_of_check table]
  have edge (i j : Nat) : RemovedKeys.Edge p.next p.handled p.cells p.contracts key i j ↔
      PropagationReplay.Edge p.incoming p.handled [] p.writes p.contracts (i,key) (j,key) := by
    simp [RemovedKeys.Edge, PropagationReplay.Edge, shown, trans, ExitTable.lookup_of_check table]
  unfold checkPass at h
  rw [exact_of_check h]
  simp only [Direct, Raw, edge, shown]

/-- When the sources already carry this key, a successful bypass implies
that the propagation pass exposes it at the target. -/
theorem visible (graph : GraphReplay.check p b views = true)
    (h : checkPass p key sources to consumers order true = true)
    (started : ∀ src ∈ sources, ProjectedFlow.Reached p (src,key)) :
    (to,key) ∈ p.visible := by
  obtain ⟨⟨src, mem, path⟩, -, exposed⟩ := (replay_iff graph h).mp rfl
  apply ((ProjectedFlow.pass_of_check (GraphReplay.boundary_of_check graph).2.2).2.2.1 _).mpr
  refine ⟨?_, exposed⟩
  clear h exposed
  induction path with
  | start => exact started src mem
  | step _ edge ih =>
    apply VisitIndex.RawReach.step ih
    rcases edge.2 with ⟨shown, normal | convert⟩ | bypass
    · exact .inl ⟨shown, .inl normal⟩
    · cases convert
    · exact .inr bypass

variable {s : PlanReplay.Source} {a : PlanReplay.Projected}

/-- Both alternatives use the same original inclusions, sources and target. -/
theorem paths (graph : GraphReplay.check p b views = true)
    (h : checkPass p key s.sources s.to consumers order direct = true)
    (plan : PlanReplay.check {s with rows := p.incoming} (some a) = true)
    (added : PlanBypass.check direct a.graph after = true)
    (accept : Test → Bool) (copy : accept .copy = true) :
    Reaches (nextBy after accept) [1] 0 ↔ Raw p key s.sources s.to consumers ∨
      PlanReplay.Path {s with rows := p.incoming} a accept := by
  rw [PlanBypass.paths plan added accept copy, replay_iff graph h]

end Yulang.BypassSearch
