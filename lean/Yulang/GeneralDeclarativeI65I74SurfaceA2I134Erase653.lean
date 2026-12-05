import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Ports653

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

open I125Upper643

def leftSlot : PortRole635 → Fin 4
  | .actual => 0 | .demand => 1 | .actualAnchor => 2 | .demandAnchor => 3

def leftRole (i : Fin 4) : PortRole635 :=
  if i.val = 0 then .actual else if i.val = 1 then .demand else
    if i.val = 2 then .actualAnchor else .demandAnchor

theorem left_slot_role (i : Fin 4) : leftSlot (leftRole i) = i := by
  apply Fin.ext
  have hi := i.isLt
  unfold leftRole
  split
  · rename_i h
    exact h.symm
  · split
    · rename_i h
      exact h.symm
    · split
      · rename_i h
        exact h.symm
      · change 3 = i.val
        omega

@[simp] theorem left_role_slot (r : PortRole635) : leftRole (leftSlot r) = r := by
  cases r <;> rfl

def valueSliceEdges (span : FileSite) : List (SourceEquality 4) :=
  let s : Site := ⟨span.lo,span.hi⟩
  [⟨0,s,leftSlot .actual,leftSlot .demand,.ordinaryValue⟩,
   ⟨0,s,leftSlot .actual,leftSlot .actualAnchor,.ordinaryValue⟩,
   ⟨0,s,leftSlot .demand,leftSlot .demandAnchor,.ordinaryValue⟩]

def LeftValueMeaning (u : Fin 4 → RegularVal635) : Prop :=
  let eqv := RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True)
  eqv (u (leftSlot .actual)) (u (leftSlot .demand)) ∧
  eqv (u (leftSlot .actual)) (u (leftSlot .actualAnchor)) ∧
  eqv (u (leftSlot .demand)) (u (leftSlot .demandAnchor))

theorem left_value_graph_exact (s : FileSite) (u : Fin 4 → RegularVal635) :
    LeftValueMeaning u ↔ (solveWrittenInputs (valueSliceEdges s)).Models (fun _ _ => True) u := by
  rw [← written_position_solver_holds631 4]
  simp [LeftValueMeaning,valueSliceEdges,AuthoredInputsHold,and_assoc,RegularInferenceModel.Equivalent]
  rfl

def restrictValue (p : PhysicalPair635) (v : Fin 8 → RegularVal635) (i : Fin 4) :
    RegularVal635 :=
  v (p.slot (leftRole i) 0)

/-- Eliminate the fake ordinary second position, not the actual row.
Every old model restricts to a model of the kept value port, and every
kept value model extends, without restricting any of its 4 coordinates.
The arbitrary common filler is never returned as an original value. -/
theorem exact_elimination_of_surrogate (p : PhysicalPair635) (s : FileSite)
    (u : Fin 4 → RegularVal635) :
    (solveWrittenInputs (valueSliceEdges s)).Models (fun _ _ => True) u ↔
    ∃ old, (solveWrittenInputs (physicalEdges635 p)).Models (fun _ _ => True) old ∧
      restrictValue p old = u := by
  rw [← left_value_graph_exact]
  constructor
  · intro first
    let vv : PhysicalKey635 → RegularVal635 :=
      fun k => if k.position = 0 then u (leftSlot k.role) else .bottom
    obtain ⟨old,assignment⟩ := lift_physical_valuation635 p vv
    have physical : PhysicalMeaning635 p vv := by
      intro i
      by_cases pos : i = 0
      · subst i
        exact first
      · simpa only [vv,PhysicalPair635.key,pos,ite_false] using
          (show RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True) .bottom .bottom ∧
              RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True) .bottom .bottom ∧
              RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True) .bottom .bottom from
            ⟨RegularInferenceModel.equivalent_refl _ _,RegularInferenceModel.equivalent_refl _ _,
              RegularInferenceModel.equivalent_refl _ _⟩)
    refine ⟨old,(physical_graph_models635 p vv old assignment).mp physical,?_⟩
    funext i
    rw [restrictValue,assignment]
    change u (leftSlot (leftRole i)) = u i
    rw [left_slot_role]
  · rintro ⟨old,model,rfl⟩
    obtain ⟨v,assignment⟩ := read_physical_valuation635 p old
    have h := (physical_graph_models635 p v old assignment).mpr model 0
    simp only [LeftValueMeaning,restrictValue,left_role_slot]
    rw [assignment .actual 0, assignment .demand 0, assignment .actualAnchor 0,
      assignment .demandAnchor 0]
    exact h

def headFirstWindow (h : HeadRead) : FileSite :=
  let lo := h.headerSite.lo + (h.head.visibility.text ++ "impl " ++ h.head.role ++ " ").utf8ByteSize
  {h.headerSite with lo := lo,hi := lo + h.head.first.emit.utf8ByteSize}

/-- No sentinel or position-1 ordinary-value edges in this output.
The original argument and binder of that position are in rowReceipt. -/
structure MixedWire where
  original : InputRead
  selection : AnchoredSelection
  firstActual : FileSite
  firstDemand : FileSite
  valueEdges : List (SourceEquality 4)
  rowEdges : List (RowKey × RowKey)
  deriving DecidableEq, Repr

def runMixedWire (files : List OriginalFile) (q : OriginalOccurrence) : Option MixedWire := do
  let out ← runCheckedPorts files q
  let a := receiverWindow out.input.argument
  let h := out.selection.receipt.head
  let d ← certifySlice files (headFirstWindow h) h.head.first.emit
  return ⟨out.input,out.selection,a,d,valueSliceEdges a,rosterFlows out.input⟩

/-- Written boundary for a successful keeper wire. It says only what the
two original byte windows and all row constraints mean. There is no
synthetic source atom in this description. -/
def MixedWireWritten (files : List OriginalFile) (q : OriginalOccurrence) (w : MixedWire) : Prop :=
  SourceIngress files q w.original ∧ w.selection.receipt.head ∈ w.original.loaded ∧
  visibleBinder w.selection.receipt.head ∧
  w.selection.receipt = makeReceipt w.original.argument w.selection.receipt.head ∧
  w.firstActual = receiverWindow w.original.argument ∧
  WindowInOriginal files w.original.argument.call.receiver.emit.toUTF8 w.firstActual ∧
  w.firstDemand = headFirstWindow w.selection.receipt.head ∧
  WindowInOriginal files w.selection.receipt.head.head.first.emit.toUTF8 w.firstDemand ∧
  w.valueEdges = valueSliceEdges w.firstActual ∧ w.rowEdges = rosterFlows w.original

theorem mixed_wire_written (files : List OriginalFile) (q : OriginalOccurrence)
    (w : MixedWire) (run : runMixedWire files q = some w) :
    MixedWireWritten files q w ∧
    ∃ out l r, runCheckedPorts files q = some out ∧
      WrittenShape out.source w.original.argument.call.receiver l ∧
      AuthPhysical635 out.source l r out.owner out.ports := by
  unfold runMixedWire at run
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨out,hout,d,ds,given⟩ := run
  cases Option.some.inj given
  obtain ⟨h,l,r,src,mem,vis,_,hr,_,_,aw,_,shape,_,_,physical⟩ :=
    checked_ports_original _ _ _ hout
  obtain ⟨loc,dw⟩ := certified_slice_in_original _ _ _ _ ds
  have same : out.selection.receipt.head = h := by rw [hr]; rfl
  refine ⟨⟨src,same.symm ▸ mem,same.symm ▸ vis,?_,rfl,aw,loc,dw,rfl,rfl⟩,
    out,l,r,hout,shape,physical⟩
  exact same.symm ▸ hr

/-- Sound and complete all-model correspondence for these emitted edges,
on both sorts. There is no existential value or row feasibility premise. -/
theorem mixed_wire_models (files : List OriginalFile) (q : OriginalOccurrence)
    (w : MixedWire) (run : runMixedWire files q = some w)
    (value : Fin 4 → RegularVal635) (rows : GlobalRows) :
    (LeftValueMeaning value ∧ SourceRosterRows w.original rows) ↔
    ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) value ∧
      rows (.seed w.original.argument.callbackSite) = w.original.argument.body.seed ∧
      GlobalModel w.rowEdges rows) := by
  have written := (mixed_wire_written _ _ _ run).1
  rw [written.2.2.2.2.2.2.2.2.1,written.2.2.2.2.2.2.2.2.2,
    ← left_value_graph_exact,← roster_model_exact]

/-- For every source assignment to the kept value port and every head
envelope family, the model extension exists exactly when its two sorts
permit it. In particular no sentinel-valued equation is imposed on the
author's row annotation. -/
theorem mixed_wire_extension_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (w : MixedWire) (run : runMixedWire files q = some w)
    (u : Fin 4 → RegularVal635) (actual : RowSet) (values : HeadRead → RowSet) :
    (LeftValueMeaning u ∧ FitsOriginalRows w.original actual values) ↔
    ((solveWrittenInputs w.valueEdges).Models (fun _ _ => True) u ∧
      ∃ rows, rows (.seed w.original.argument.callbackSite) = w.original.argument.body.seed ∧
        GlobalModel w.rowEdges rows ∧ rows (.argument w.original.argument.argumentSite) = actual ∧
        ∀ h ∈ w.original.loaded,
          rows (.head h.headerSite) = values h ∧ rows (.binder h.binderSite) = values h) := by
  have written := (mixed_wire_written _ _ _ run).1
  rw [written.2.2.2.2.2.2.2.2.1,written.2.2.2.2.2.2.2.2.2,
    ← left_value_graph_exact,← row_family_exact_graph]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
