import Yulang.GeneralDeclarativeI65I74G17OriginalReceipts531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414.FiniteClosure496 (Walk)

inductive SourceWalk531 (r : Nat → Nat → Prop) : Nat → Nat → Prop where
  | one : r a b → SourceWalk531 r a b
  | more : SourceWalk531 r a b → SourceWalk531 r b c → SourceWalk531 r a c

def OriginalArcAt531 (w : SupportWire531) (arc : PhysicalSite531 → PhysicalSite531 → Prop)
    (i j : Nat) : Prop :=
  ∃ c d : Cell531, w.cells[i]? = some c ∧ w.cells[j]? = some d ∧ arc c.site d.site

theorem table_edges_are_equivalent_to_the_original_physical_arcs531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc) (i j : Nat) :
    a.w.table.edge i j = true ↔ OriginalArcAt531 a.w arc i j := by
  rw [support_graph_is_bound_to_exact_listed_physical_positions531]
  constructor
  · rintro ⟨ib,jb,edge⟩
    let c := a.w.cells[i]
    let d := a.w.cells[j]
    have hi : a.w.cells[i]? = some c := List.getElem?_eq_getElem ib
    have hj : a.w.cells[j]? = some d := List.getElem?_eq_getElem jb
    exact ⟨c,d,hi,hj,(a.arcs i j c d hi hj).mp edge⟩
  · rintro ⟨c,d,hi,hj,seen⟩
    exact ⟨(List.getElem?_eq_some_iff.mp hi).1,(List.getElem?_eq_some_iff.mp hj).1,
      (a.arcs i j c d hi hj).mpr seen⟩

theorem finite_original_paths_read_real_edges_at_every_stage531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc) (i j : Nat) :
    Path531 a.w.table i j ↔ i = j ∨ SourceWalk531 (OriginalArcAt531 a.w arc) i j := by
  unfold Path531
  apply or_congr Iff.rfl
  constructor
  · intro h
    induction h with
    | step edge => exact .one ((table_edges_are_equivalent_to_the_original_physical_arcs531 a ..).mp edge)
    | along _ _ p q => exact .more p q
  · intro h
    induction h with
    | one edge => exact .step ((table_edges_are_equivalent_to_the_original_physical_arcs531 a ..).mpr edge)
    | more _ _ p q => exact .along p q

def ScopedIndependentReceipt531 {R : SourcePrimitives} {s : FullState}
    {q : Request} {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc) : Prop :=
  ∃ (i : Nat) (c : Cell531), a.w.cells[i]? = some c ∧
    (a.root = i ∨ SourceWalk531 (OriginalArcAt531 a.w arc) a.root i) ∧
    (Nonempty (AuthoredHeadReceipt531 s.base c.site) ∨ Nonempty (CompletedHeadReceipt531 R s allow c.site))

theorem independent_mark_reflects_real_receipt_along_an_original_path531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc) :
    Independent531 a.w.table a.root ↔ ScopedIndependentReceipt531 a := by
  constructor
  · rintro (⟨i,_,p,mark⟩ | ⟨i,_,p,mark⟩)
    · obtain ⟨c,atC,style⟩ := (source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mp mark
      exact ⟨i,c,atC,(finite_original_paths_read_real_edges_at_every_stage531 ..).mp p,
        .inl ((a.authored i c atC).mp style)⟩
    · obtain ⟨c,atC,style⟩ := (source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mp mark
      exact ⟨i,c,atC,(finite_original_paths_read_real_edges_at_every_stage531 ..).mp p,
        .inr ((a.completed i c atC).mp style)⟩
  · rintro ⟨i,c,atC,p,seed|done⟩
    · exact .inl ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp atC).1,
        (finite_original_paths_read_real_edges_at_every_stage531 ..).mpr p,
        (source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mpr
          ⟨c,atC,(a.authored i c atC).mpr seed⟩⟩
    · exact .inr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp atC).1,
        (finite_original_paths_read_real_edges_at_every_stage531 ..).mpr p,
        (source_mark_recovers_its_actual_cell_not_a_same_value_cell531 ..).mpr
          ⟨c,atC,(a.completed i c atC).mpr done⟩⟩

theorem old_finished_or_authored_original_read_reopens_in_the_same_raw_state531
    {R : SourcePrimitives} {s : FullState} {q : Request} {allow : PortAuthority531 s.base}
    {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : OriginalSupportScope531 R s q allow arc) :
    rawPending531 s.base q a.w.table a.root = .reopenHead ↔
      ¬ RootCycle s.base q ∧ ScopedIndependentReceipt531 a := by
  rw [independent_receipt_reopens_only_after_raw_safety531,
    independent_mark_reflects_real_receipt_along_an_original_path531]

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
