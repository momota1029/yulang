import Yulang.CallbackEvidence

/-!
One pass through the boundary loops of Graph::propagate after its early
return guard. Roots are members followed by boundaries. The graph,
observers, action paths, nonempty and pure rows, parameter declarations
and callback cut order are supplied by the caller. The scans determine
the order of inputs within each call, including repeated source rows.
An attempt records the source, visit order, candidate targets and decision.
-/
namespace Yulang.BoundaryWrites

open BoundaryShape (Arrow Port)
open BoundaryCut (Rows)
open CallbackClosure (Cut)
open ExitTable (Write)

abbrev Param := Arrow × Bool × Nat
abbrev Attempt := Nat × List Nat × List Nat × Bool
abbrev InterfaceReport := Nat × List Nat × List Nat × List Nat × List Attempt
abbrev Scan := List Nat × List Arrow
abbrev BoundReport := Arrow × List Nat × Scan × Scan × List Attempt
abbrev Call := Sum Nat Cut

def schedule (observers roots : List Nat) (params : List Param) (cuts : List Cut) : List Call :=
  roots.map Sum.inl ++
    if params.isEmpty || observers.isEmpty then []
    else (((params.filter fun (p : Param) => p.2.1).map fun (p : Param) => (p.1, ([] : List Nat))) ++ cuts).map Sum.inr

def grants : Call → List Nat
  | .inl _ => []
  | .inr (_, owners) => owners

def stop : Call → Bool
  | .inl _ => false
  | .inr _ => true

structure Run where
  site : Call
  inputs : List Nat
  outputs : List Nat
  attempts : List Attempt

private def fromInterface : InterfaceReport → Run
  | (root, _, inputs, outputs, attempts) => ⟨.inl root, inputs, outputs, attempts⟩

private def fromBound (pureRows : List Nat) : BoundReport → Run
  | (a, owners, input, output, attempts) =>
    ⟨.inr (a, owners), input.2.map (·.2.2), a.2.2 :: output.2.map (·.2.2) ++ pureRows, attempts⟩

def runs (pureRows : List Nat) (interfaces : List InterfaceReport) (bounds : List BoundReport) :=
  interfaces.map fromInterface ++ bounds.map (fromBound pureRows)

def Run.writes (r : Run) : List Write :=
  r.attempts.map fun (src, _, targets, accepted) => (src, targets, grants r.site, accepted)

private def interfaceOK (ports : List Port) (actions : Rows) (nonempty pureRows : List Nat) :
    InterfaceReport → Bool
  | (root, order, inputs, outputs, _) =>
    BoundaryShape.checkInterface ports root order actions nonempty pureRows inputs outputs

/-- Only a leaf may omit the input scan. The output scan is skipped exactly
when the input yielded no arrows. -/
private def boundOK (ports : List Port) : BoundReport → Bool
  | (a, _, (order, xs), (out, ys), _) =>
    (!order.isEmpty || match ports[a.1]? with
      | some (none, none, _, [], _) => true
      | _ => false) &&
    BoundaryShape.checkValue ports a.1 (if order.isEmpty then [a.1] else order) xs &&
    (if xs.isEmpty then out.isEmpty && ys.isEmpty
     else BoundaryShape.checkValue ports a.2.1 out ys)

private def runOK (next : Rows) (observers : List Nat) (r : Run) : Bool :=
  r.attempts.map Prod.fst == r.inputs &&
  r.attempts.all fun (src, order, targets, accepted) =>
    BoundaryCut.check next src r.outputs observers order targets (stop r.site) accepted

def check (ports : List Port) (next actions : Rows) (nonempty pureRows observers roots : List Nat)
    (params : List Param) (cuts : List Cut) (interfaces : List InterfaceReport)
    (bounds : List BoundReport) (writes : List Write) : Bool :=
  let trace := runs pureRows interfaces bounds
  (!(params.isEmpty || observers.isEmpty) || cuts.isEmpty) &&
  trace.map Run.site == schedule observers roots params cuts &&
  interfaces.all (interfaceOK ports actions nonempty pureRows) &&
  bounds.all (boundOK ports) &&
  trace.all (runOK next observers) &&
  writes == trace.flatMap Run.writes

def Input (ports : List Port) (actions : Rows) (nonempty : List Nat) (site : Call) (i : Nat) : Prop :=
  match site with
  | .inl root => BoundaryShape.Input ports root actions nonempty i
  | .inr (a, _) => ∃ f, CallbackStep.Via ports true a.1 f ∧ f.2.2 = i

def Output (ports : List Port) (pureRows : List Nat) (site : Call) (i : Nat) : Prop :=
  match site with
  | .inl root => BoundaryShape.Output ports root pureRows i
  | .inr (a, _) => i = a.2.2 ∨ (∃ f, CallbackStep.Via ports true a.2.1 f ∧ f.2.2 = i) ∨ i ∈ pureRows

variable {ports : List Port} {next actions : Rows} {nonempty pureRows observers roots : List Nat}
    {params : List Param} {cuts : List Cut} {interfaces : List InterfaceReport}
    {bounds : List BoundReport} {writes : List Write} {r : Run} {src : Nat}

local notation "OK" =>
  check ports next actions nonempty pureRows observers roots params cuts interfaces bounds writes = true

private theorem shapes (h : OK) (mem : r ∈ runs pureRows interfaces bounds) :
    (∀ i, i ∈ r.inputs ↔ Input ports actions nonempty r.site i) ∧
    (∀ i, i ∈ r.inputs → ∀ j, j ∈ r.outputs ↔ Output ports pureRows r.site j) := by
  simp only [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  rcases List.mem_append.mp mem with left | right
  · obtain ⟨⟨root, order, inputs, outputs, attempts⟩, seen, rfl⟩ := List.mem_map.mp left
    obtain ⟨_, ins, outs⟩ := BoundaryShape.interface_exact (h.1.1.1.2 _ seen)
    exact ⟨ins, fun _ _ => outs⟩
  · obtain ⟨⟨a, owners, ⟨order, xs⟩, ⟨out, ys⟩, attempts⟩, seen, rfl⟩ := List.mem_map.mp right
    have checked := h.1.1.2 _ seen
    simp only [boundOK, Bool.and_eq_true_iff] at checked
    have ins := (BoundaryShape.value_exact checked.1.2).2
    constructor
    · intro i
      simp only [fromBound, Input, List.mem_map, ins, CallbackStep.Via]
    · intro i input j
      have present : xs ≠ [] := by
        intro empty
        simp [fromBound, empty] at input
      have outScan : BoundaryShape.checkValue ports a.2.1 out ys = true := by
        simpa [present] using checked.2
      have outs := (BoundaryShape.value_exact outScan).2
      simp only [fromBound, Output, List.mem_cons, List.mem_append, List.mem_map, outs,
        CallbackStep.Via, or_assoc]

/-- Only parameter visits stop at the first output. -/
inductive Route (ports : List Port) (next : Rows) (pureRows : List Nat)
    (site : Call) (src : Nat) : Nat → Prop
  | start : Route ports next pureRows site src src
  | step {i j} : Route ports next pureRows site src i →
      (stop site = false ∨ ¬Output ports pureRows site i) → j ∈ BoundaryCut.row next i →
      Route ports next pureRows site src j

private theorem route_iff {site : Call} {outputs : List Nat}
    (out : ∀ i, i ∈ outputs ↔ Output ports pureRows site i) (i : Nat) :
    ReachCertificate.Reaches (BoundaryCut.cut next outputs (stop site)) [src] i ↔
      Route ports next pureRows site src i := by
  constructor
  · intro path
    induction path with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .start
    | step _ edge ih =>
      rw [BoundaryCut.mem_cut, out] at edge
      exact .step ih edge.1 edge.2
  · intro path
    induction path with
    | start => exact .seed (by simp)
    | step _ allowed edge ih =>
      exact .step ih (by rw [BoundaryCut.mem_cut, out]; exact ⟨allowed, edge⟩)

def Correct (ports : List Port) (next actions : Rows) (nonempty pureRows observers : List Nat)
    (site : Call) (w : Write) : Prop :=
  Input ports actions nonempty site w.1 ∧ w.2.2.1 = grants site ∧
  (∀ j, j ∈ w.2.1 ↔ Route ports next pureRows site w.1 j ∧ Output ports pureRows site j) ∧
  (w.2.2.2 = true ↔ stop site = false ∨
    ∃ i, Route ports next pureRows site w.1 i ∧ ¬Output ports pureRows site i ∧ i ∈ observers)

/-- Exact order and multiplicity of calls and attempts, including empty
calls and rejected writes. Each visit yields its sources in scan order. -/
theorem chronological (h : OK) :
    (runs pureRows interfaces bounds).map Run.site = schedule observers roots params cuts ∧
    writes = (runs pureRows interfaces bounds).flatMap Run.writes ∧
    ∀ r ∈ runs pureRows interfaces bounds,
      r.writes.map Prod.fst = r.inputs ∧
      (∀ i, i ∈ r.inputs ↔ Input ports actions nonempty r.site i) ∧
      ∀ w ∈ r.writes, Correct ports next actions nonempty pureRows observers r.site w := by
  have ok := h
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1.1.2, h.2, ?_⟩
  intro run mem
  have cert := h.1.2 run mem
  simp only [runOK, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true] at cert
  obtain ⟨ins, outs⟩ := shapes ok mem
  refine ⟨?_, ins, ?_⟩
  · rw [Run.writes, List.map_map]
    exact cert.1
  intro w present
  obtain ⟨⟨i, order, targets, accepted⟩, attempt, rfl⟩ := List.mem_map.mp present
  have input : i ∈ run.inputs := by
    rw [← cert.1]
    exact List.mem_map_of_mem attempt
  have out := outs i input
  refine ⟨(ins i).mp input, rfl, ?_⟩
  simpa only [route_iff out, out] using BoundaryCut.exact_of_check (cert.2 _ attempt)

theorem exact_of_check (h : OK) {w : Write} (mem : w ∈ writes) :
    ∃ site ∈ schedule observers roots params cuts,
      Correct ports next actions nonempty pureRows observers site w := by
  obtain ⟨calls, eq, valid⟩ := chronological h
  rw [eq, List.mem_flatMap] at mem
  obtain ⟨run, present, has⟩ := mem
  exact ⟨run.site, calls ▸ List.mem_map_of_mem present, (valid run present).2.2 w has⟩

theorem complete_of_check (h : OK) {site : Call}
    (present : site ∈ schedule observers roots params cuts)
    (input : Input ports actions nonempty site src) :
    ∃ w ∈ writes, w.1 = src ∧ Correct ports next actions nonempty pureRows observers site w := by
  obtain ⟨calls, eq, valid⟩ := chronological h
  rw [← calls, List.mem_map] at present
  obtain ⟨run, mem, rfl⟩ := present
  obtain ⟨keys, inputs, correct⟩ := valid run mem
  have has := (inputs src).mpr input
  rw [← keys, List.mem_map] at has
  obtain ⟨w, written, key⟩ := has
  exact ⟨w, eq.symm ▸ List.mem_flatMap.mpr ⟨run, mem, written⟩, key, correct w written⟩

variable {targets owners : List Nat} {history : List Write}

private theorem last_append :
    ExitTable.Last (history ++ writes) src targets owners ↔
      ExitTable.Last writes src targets owners ∨
      (ExitTable.Last history src targets owners ∧
        ∀ w ∈ writes, w.1 = src → w.2.2.2 = false) := by
  constructor
  · rintro ⟨before, after, split, fresh⟩
    rcases List.append_eq_append_iff.mp split with ⟨mid, _, eq⟩ | ⟨mid, past, eq⟩
    · exact .inl ⟨mid, after, eq, fresh⟩
    cases mid with
    | nil =>
      rw [List.nil_append] at eq
      exact .inl ⟨[], after, eq.symm, fresh⟩
    | cons w rest =>
      rw [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .inr ⟨⟨before, rest, past, fun x h => fresh x (List.mem_append_left _ h)⟩,
        fun x h => fresh x (List.mem_append_right _ h)⟩
  · rintro (⟨before, after, rfl, fresh⟩ | ⟨⟨before, after, rfl, fresh⟩, later⟩)
    · exact ⟨history ++ before, after, by simp, fresh⟩
    · refine ⟨before, after ++ writes, by simp, ?_⟩
      intro w mem
      exact (List.mem_append.mp mem).elim (fresh w) (later w)

/-- If propagation reuses an exits table, a prior cell survives precisely
when no write of this pass was accepted for that source. -/
theorem cell_of_checks (h : OK) {cells : List ExitTable.Cell}
    (table : ExitTable.check (history ++ writes) cells = true) :
    (src, targets, owners) ∈ cells ↔
      (ExitTable.Last writes src targets owners ∧
        ∃ site ∈ schedule observers roots params cuts,
          Correct ports next actions nonempty pureRows observers site (src, targets, owners, true)) ∨
      (ExitTable.Last history src targets owners ∧
        ∀ w ∈ writes, w.1 = src → w.2.2.2 = false) := by
  rw [ExitTable.exact_of_check table, last_append]
  apply or_congr_left
  refine ⟨fun last => ⟨last, ?_⟩, And.left⟩
  obtain ⟨before, after, eq, _⟩ := last
  exact exact_of_check h (List.mem_iff_append.mpr ⟨before, after, eq⟩)

/-- A nonempty grant list can only come from a callback cut. Its owners
are exactly the ones required by the port paths and call tests for the
selected arrow. This also holds for rejected attempts. -/
theorem callback_of_checks (h : OK) {forwarded : Rows} {contracts : ExitTable.Contracts}
    {scans : List CallbackEvidence.ScanReport} {calls : List CallbackEvidence.CallReport}
    {starts : List CallbackIndex.SeedReport} {visits : List CallbackIndex.StepReport}
    (callback : CallbackEvidence.check ports next forwarded contracts
      (params.map fun p => (p.1, p.2.2)) scans calls starts visits cuts = true)
    {w : Write} (mem : w ∈ writes) (outer : w.2.2.1 ≠ []) :
    ∃ f, (f, w.2.2.1) ∈ cuts ∧
      Correct ports next actions nonempty pureRows observers (.inr (f, w.2.2.1)) w ∧
      ∀ owner, owner ∈ w.2.2.1 ↔ CallbackEvidence.Requested ports next forwarded contracts
        (params.map fun p => (p.1, p.2.2)) f owner := by
  obtain ⟨site, scheduled, correct⟩ := exact_of_check h mem
  rcases site with root | ⟨f, os⟩
  · exact (outer correct.2.1).elim
  have eq : w.2.2.1 = os := correct.2.1
  subst os
  have present : (f, w.2.2.1) ∈ cuts := by
    unfold schedule at scheduled
    split at scheduled <;> simp [outer] at scheduled
    exact scheduled
  exact ⟨f, present, correct, (CallbackEvidence.owners_of_check callback present).2.2.2⟩

end Yulang.BoundaryWrites
