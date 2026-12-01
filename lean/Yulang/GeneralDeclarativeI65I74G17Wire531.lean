import Yulang.GeneralDeclarativeI65I74G17RawGate531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531

inductive PhysicalKind531 where
  | argument | completion | emitted
  deriving DecidableEq, Repr

structure PhysicalSite531 where
  occurrence : List Nat
  role : Nat
  kind : PhysicalKind531
  ordinal : Nat
  lower : Nat
  deriving DecidableEq, Repr

inductive GroundMark531 where
  | structural | authored | completed | unfinished
  deriving DecidableEq, Repr

structure Cell531 where
  site : PhysicalSite531
  mark : GroundMark531
  deriving DecidableEq, Repr

/-- Indices identify positions in this finite table, not new raw names
and not aliases of different occurrences at the same logical slot. -/
structure SupportWire531 where
  cells : List Cell531
  edges : List (Nat × Nat)
  deriving DecidableEq, Repr

def SupportWire531.atMark (w : SupportWire531) (i : Nat) (mark : GroundMark531) : Bool :=
  ((w.cells[i]?).map (·.mark)) == some mark

def SupportWire531.orderedGraph (w : SupportWire531) (i j : Nat) : Bool :=
  decide (i < w.cells.length ∧ j < w.cells.length ∧ (i,j) ∈ w.edges)

def SupportWire531.table (w : SupportWire531) : SupportTable531 where
  sites := List.range w.cells.length
  edge := w.orderedGraph
  authored i := w.atMark i .authored
  completed i := w.atMark i .completed
  unfinished i := w.atMark i .unfinished
  bounded := by
    intro i j h
    have bounds := of_decide_eq_true h
    exact ⟨List.mem_range.mpr bounds.1,List.mem_range.mpr bounds.2.1⟩

theorem support_graph_is_bound_to_exact_listed_physical_positions531
    (w : SupportWire531) (i j : Nat) :
    w.table.edge i j = true ↔ i < w.cells.length ∧ j < w.cells.length ∧ (i,j) ∈ w.edges := by
  simp [SupportWire531.table,SupportWire531.orderedGraph]

theorem source_mark_recovers_its_actual_cell_not_a_same_value_cell531
    (w : SupportWire531) (i : Nat) (mark : GroundMark531) :
    w.atMark i mark = true ↔ ∃ c, w.cells[i]? = some c ∧ c.mark = mark := by
  cases h : w.cells[i]? <;> simp [SupportWire531.atMark,h]

structure ScopedReport531 where
  root : Nat
  tape : SupportWire531
  verdict : ScopeVerdict531
  shape : Option PendingShape531
  deriving DecidableEq, Repr

def exactReport531 (s : State) (q : Request) (w : SupportWire531) (root : Nat) : ScopedReport531 :=
  let verdict := rawPending531 s q w.table root
  ⟨root,w,verdict,if verdict = .genuinePending then some (pendingShape531 w.table root) else none⟩

def checkScopedReport531 (s : State) (q : Request) (w : SupportWire531) (r : Nat)
    (offered : ScopedReport531) : Bool :=
  decide (offered = exactReport531 s q w r)

theorem exact_pending_report_reflects_full_table_and_original_root_position531
    (s : State) (q : Request) (w : SupportWire531) (root : Nat) (offer : ScopedReport531) :
    checkScopedReport531 s q w root offer = true ↔ offer = exactReport531 s q w root := by
  simp [checkScopedReport531]

theorem different_original_cell_tape_cannot_become_a_pending_report531
    (s : State) (q : Request) (w : SupportWire531) (root : Nat)
    (offer : ScopedReport531) (wrong : offer.tape ≠ w) :
    checkScopedReport531 s q w root offer = false := by
  have no : offer ≠ exactReport531 s q w root :=
    fun h => wrong (congrArg ScopedReport531.tape h)
  simp [checkScopedReport531,no]

theorem computed_shape_is_present_exactly_for_the_real_pending_case531
    (s : State) (q : Request) (w : SupportWire531) (root : Nat) (shape : PendingShape531) :
    (exactReport531 s q w root).shape = some shape ↔
      (¬ RootCycle s q ∧ ¬ Independent531 w.table root ∧ HasUnfinished531 w.table root) ∧
        pendingShape531 w.table root = shape := by
  rw [←raw_safe_genuine_pending_is_not_a_missing_head_observation531]
  change (if rawPending531 s q w.table root = .genuinePending then
    some (pendingShape531 w.table root) else none) = some shape ↔ _
  by_cases h : rawPending531 s q w.table root = .genuinePending <;> simp [h]

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
