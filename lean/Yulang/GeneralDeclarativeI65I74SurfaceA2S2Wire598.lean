import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Ingress598

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (RootRow)

theorem original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps
    {b : ByteArray} {q : Nat} {p : Prefix} (h : lowerOriginal b q = some p) :
    p.equations[0]? = some (RootRow q) ∧
    p.eqAddresses = List.range p.equations.length ∧
    p.edgeAddresses = List.range p.edges.length ∧ p.preSteps = [] := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := lowerOriginal_iff_exact_original_ingress.mp h
  simp [makePrefix,Prefix.equations,OrdinaryOrigin.equation]

private theorem physical_address_reads_exactly_its_index (count i : Nat) :
    (List.range count)[i]? = some i ↔ i < count := by
  exact ⟨fun h => by simpa using (List.getElem?_eq_some_iff.mp h).1,List.getElem?_range⟩

theorem accepted_wire_has_neither_hidden_nor_extra_equation_addresses
    {b : ByteArray} {q : Nat} {p : Prefix} (good : checkPrefix b q p = true) (i : Nat) :
    p.eqAddresses[i]? = some i ↔ i < p.equations.length := by
  have wire := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps
    (checkPrefix_iff_output_of_the_same_original_bytes.mp good)
  rw [wire.2.1]
  exact physical_address_reads_exactly_its_index _ i

theorem accepted_wire_has_neither_hidden_nor_extra_interval_addresses
    {b : ByteArray} {q : Nat} {p : Prefix} (good : checkPrefix b q p = true) (i : Nat) :
    p.edgeAddresses[i]? = some i ↔ i < p.edges.length := by
  have wire := original_lowering_has_the_complete_ordered_raw_wire_and_empty_steps
    (checkPrefix_iff_output_of_the_same_original_bytes.mp good)
  rw [wire.2.2.1]
  exact physical_address_reads_exactly_its_index _ i

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
