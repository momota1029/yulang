import Yulang.ProjectedFlow
import Yulang.BoundaryWrites
import Yulang.BoundaryRegistration

/-!
One certificate per observed SCC pass, shared across all of its projections.
The declaration-time observations are separate from the solved port table.
The same contracts, adjacency, exits, operations and observers are used for
all later checks. Earlier passes may already have installed some exits.
-/
namespace Yulang.GraphReplay
open BoundaryCut (Rows)
open BoundaryShape (Port Arrow)
open BoundaryWrites (Param InterfaceReport BoundReport)
open ProjectedFlow (Pass View)

structure Registration where
  arrows : List (Nat × Arrow)
  computations : List Nat
  root : Nat
  lambda : Bool
  count : Nat
  stages : List Nat
  entries : List Param

def Registration.check (r : Registration) :=
  BoundaryRegistration.check r.arrows r.computations r.root r.lambda r.count r.stages r.entries

structure Boundaries where
  registrations : List Registration
  params : List Param
  ports : List Port
  forwarded : Rows
  actions : Rows
  pureRows : List Nat
  observers : List Nat
  roots : List Nat
  scans : List CallbackEvidence.ScanReport
  calls : List CallbackEvidence.CallReport
  starts : List CallbackIndex.SeedReport
  visits : List CallbackIndex.StepReport
  cuts : List CallbackClosure.Cut
  interfaces : List InterfaceReport
  bounds : List BoundReport
  history : List ExitTable.Write
  writes : List ExitTable.Write

def Boundaries.sites (b : Boundaries) := b.params.map fun p => (p.1, p.2.2)

def callbacks (p : Pass) (b : Boundaries) :=
  CallbackEvidence.check b.ports p.next b.forwarded p.contracts b.sites
    b.scans b.calls b.starts b.visits b.cuts

def boundary (p : Pass) (b : Boundaries) :=
  BoundaryWrites.check b.ports p.next b.actions (p.incoming.map Prod.fst) b.pureRows
    b.observers b.roots b.params b.cuts b.interfaces b.bounds b.writes

def check (p : Pass) (b : Boundaries) (views : List View) : Bool :=
  b.registrations.all Registration.check &&
  b.params == b.registrations.flatMap Registration.entries &&
  (p.incoming.all fun r => !r.2.isEmpty) &&
  (p.handled.all fun s => b.observers.contains s.1) &&
  (b.observers.isEmpty || callbacks p b) &&
  boundary p b &&
  p.writes == b.history ++ b.writes &&
  (ProjectedFlow.check p views && views.all (fun v => v.forwarded == b.forwarded))

variable {p : Pass} {b : Boundaries} {views : List View} {v : View}
local notation "OK" => check p b views = true

theorem parameters (h : OK) (a : Arrow) (direct : Bool) (n : Nat) :
    (a,direct,n) ∈ b.params ↔
      ∃ r ∈ b.registrations,
        (∃ i, BoundaryRegistration.Stage r.arrows r.lambda r.root i ∧ r.arrows.lookup i = some a) ∧
        BoundaryRegistration.Register r.arrows r.computations r.lambda r.count a direct n := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨valid, equal⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [equal, List.mem_flatMap]
  exact exists_congr fun r => and_congr_right fun mem =>
    (BoundaryRegistration.exact_of_check (valid r mem)).2 _ _ _

theorem boundary_of_check (h : OK) : boundary p b = true ∧
    p.writes = b.history ++ b.writes ∧ ProjectedFlow.check p views = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2.1⟩

/-- Concrete keys, open origins, and subtraction on each call origin.
Plans attached to these atoms are not interpreted here. -/
theorem projection (h : OK) (mem : v ∈ views) :
    (∀ k, k ∈ v.ops ↔ ProjectedFlow.Emits p (v.row, k)) ∧
    (∀ i fwd, (∃ walk probes ks, (i, fwd, walk, probes, ks) ∈ v.returns) ↔
      ProjectedFlow.Origin v i fwd) ∧
    (∀ i fwd walk probes ks, (i, fwd, walk, probes, ks) ∈ v.returns →
      ∀ k, k ∈ ks ↔ ProjectedFlow.Erased p i v.row fwd k) :=
  ProjectedFlow.exact_of_check (boundary_of_check h).2.2 mem

/-- Test open origins before any condensation, and use the same forwarding
table that distinguished calling an argument from returning it. -/
theorem origins (h : OK) (mem : v ∈ views) (i : Nat) (f : Bool) :
    (∃ walk probes ks, (i, f, walk, probes, ks) ∈ v.returns) ↔
      i ∈ ProjectedFlow.registered v ∧ SchemeRow.Path (SchemeRow.Edge p.incoming) i v.row ∧
      (f = true ↔ SchemeRow.Path (SchemeRow.Edge b.forwarded) i v.row) := by
  have same := beq_iff_eq.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 _ mem)
  have sources := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (boundary_of_check h).2.2).2 _ mem)).1
  rw [ProjectedFlow.original_iff sources, ProjectedFlow.Original, same]

private theorem active {src : Nat} {ts owners : List Nat} (h : OK)
    (last : ExitTable.Last b.writes src ts owners) (outer : owners ≠ []) :
    callbacks p b = true := by
  have writes := (boundary_of_check h).1
  obtain ⟨before, after, eq, _⟩ := last
  have has : (src, ts, owners, true) ∈ b.writes := List.mem_iff_append.mpr ⟨before, after, eq⟩
  obtain ⟨site, scheduled, correct⟩ := BoundaryWrites.exact_of_check writes has
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
  apply h.1.1.1.2.resolve_left
  intro empty
  simp [BoundaryWrites.schedule,empty] at scheduled
  obtain ⟨_, _, rfl⟩ := scheduled
  exact outer correct.2.1

private theorem installed {src : Nat} {ts owners : List Nat} (h : OK)
    (last : ExitTable.Last b.writes src ts owners) :
    ExitTable.Last p.writes src ts owners := by
  obtain ⟨before, after, eq, final⟩ := last
  exact ⟨b.history ++ before, after, by rw [(boundary_of_check h).2.1, eq, List.append_assoc], final⟩

/-- A nonempty outer list installed by this pass is exactly the family of
owners obtained from port paths. For a result on this exit we can therefore
state membership without accepting any list of grant bits or intermediate
visible operations on trust. -/
theorem callback_projection {ts owners : List Nat} (h : OK) (mem : v ∈ views)
    (last : ExitTable.Last b.writes v.row ts owners) (outer : owners ≠ []) :
    ∃ f, (∀ owner, owner ∈ owners ↔
      CallbackEvidence.Requested b.ports p.next b.forwarded p.contracts b.sites f owner) ∧
      ∀ k, k ∈ v.ops ↔ ProjectedFlow.Reached p (v.row, k) ∧ (v.row, k) ∉ p.handled ∧
        ExitTable.Allows p.contracts k.1 v.row True ∧
        ∀ owner, CallbackEvidence.Requested b.ports p.next b.forwarded p.contracts b.sites f owner →
          ExitTable.Allows p.contracts k.1 owner False := by
  have cb := active h last outer
  have final := installed h last
  obtain ⟨before, after, eq, _⟩ := last
  have has : (v.row, ts, owners, true) ∈ b.writes := List.mem_iff_append.mpr ⟨before, after, eq⟩
  obtain ⟨valid, _, projected⟩ := boundary_of_check h
  obtain ⟨f, cut, _, own⟩ := BoundaryWrites.callback_of_checks valid cb has outer
  refine ⟨f, own, fun k => ?_⟩
  rw [(projection h mem).1, ProjectedFlow.Emits,
    ← CallbackEvidence.permitted_of_check cb cut v.row k.1]
  simp only [ProjectedFlow.check, ProjectedFlow.verifyPass, PropagationReplay.check,
    Bool.and_eq_true] at projected
  have table := projected.1.2.1.1.1.1
  rw [PropagationReplay.Exposed]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact fun allow => allow ts owners final
  · intro allow xs os lastWrite
    have same := (ExitTable.lookup_of_check table).mpr final
    rw [(ExitTable.lookup_of_check table).mpr lastWrite] at same
    cases same
    exact allow

end Yulang.GraphReplay
