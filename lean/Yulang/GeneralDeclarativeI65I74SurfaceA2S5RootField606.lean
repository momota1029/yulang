import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootCover606

/-! The actual pre-head root reader may descend its original field
even when candidate enumerators would return no child heads. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned labelKey)
open Payload DemandGate
open Yulang.I107FixedGoals550
open CommonDeclaredNominalInspection (Registry)
open CommonRecursiveNominalIntervals (Endpoint)

private theorem actual_roster_recovers_its_preparation
    {b : ByteArray} {q : Nat} {p : Prepared} {seats : List Seat}
    (roster : rosterOriginal b q = some (p,seats)) :
    prepareOriginal b q = some p := by
  unfold rosterOriginal at roster
  cases prep : prepareOriginal b q with
  | none => simp [prep] at roster
  | some x =>
    cases written : atStmt x.origins.file q with
    | none => simp [prep,written] at roster
    | some stmt =>
      cases stmt <;> simp [prep,written] at roster
      exact congrArg some roster.1

theorem exact_prehead_record_supplies_its_real_field_and_endpoint_values
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared} {seats : List Seat}
    {d : Demand} {w : Where} {i l entry port : Nat}
    (source : WrittenDemand b f q c p d w)
    (roster : rosterOriginal b q = some (p,seats))
    (exactRoster : ExactOriginalRoster b f q c p seats)
    (read : readOriginalDemandRoot b q = some (some (d,.recordRoot i l entry port)))
    (observed : ExactOuter f q c p (.recordRoot i l entry port)) :
    ExactField b f q c p d (.recordRoot i l entry port) := by
  obtain ⟨r,arg,origin,operand,label,decoded,_⟩ :=
    exact_recursive_outer_determines_its_written_payload_coordinates exactRoster.prepared observed
  obtain ⟨distinct,eq⟩ := actual_recursive_inspection_ports_are_distinct_but_carry_equal_solved_types
    (actual_roster_recovers_its_preparation roster) exactRoster.prepared observed
  have physical := observed
  obtain ⟨_,_,_,_,_,_,_,_,_,portAt,_⟩ := physical
  obtain ⟨_,_,_,_,itemPort,_,_⟩ := source
  exact ⟨⟨i,l,entry,port,0,returned i⟩,by simp [readField,read,roster,decoded],
    rfl,itemPort.trans portAt.symm,portAt,distinct,eq,r,arg,origin,operand,label⟩

theorem no_prehead_field_means_no_additional_structural_edge
    {b : ByteArray} {q : Nat} (none : readField b q = some Option.none) :
    ∀ a z, ¬ OriginalPreHeadEdge b q a z := by
  intro a z
  rintro ⟨step,ran,_,_⟩
  rw [none] at ran
  simp at ran

theorem recovered_prehead_field_supplies_both_quotient_edge_directions
    {b : ByteArray} {f : File} {q : Nat} {c : Call} {p : Prepared}
    {d : Demand} {i l entry port : Nat}
    (actual : ExactField b f q c p d (.recordRoot i l entry port))
    (registry : Registry) :
    SingletonObligations registry p.leastModel (OriginalPreHeadEdge b q) (ordinaryPort d.itemPort) true := by
  obtain ⟨s,read,same,rootAt,_,_,values,_⟩ := actual
  subst s
  have compare := actual_equal_port_values_supply_declared_ordinary_comparison registry p.leastModel values
  constructor
  · intro a z edge
    obtain ⟨other,got,source,target⟩ := edge
    have eq : other = ⟨i,l,entry,port,0,returned i⟩ :=
      Option.some.inj (Option.some.inj (got.symm.trans read))
    subst other
    subst a
    subst z
    rw [rootAt]
    exact ⟨rfl,⟨_,rfl⟩,compare,rfl⟩
  · intro _
    rw [rootAt]
    exact ⟨ordinaryPort (returned i),⟨⟨i,l,entry,port,0,returned i⟩,read,rfl,rfl⟩,
      ⟨compare.2,compare.1⟩⟩

theorem a_ground_prehead_has_a_faithful_empty_ordinary_cover
    {b : ByteArray} {q p : Nat} (read : readField b q = some none)
    (registry : Registry) (m : Assignment550) :
    SingletonObligations registry m (OriginalPreHeadEdge b q) (ordinaryPort p) false := by
  exact ⟨fun a z h => False.elim (no_prehead_field_means_no_additional_structural_edge read a z h),
    by intro h; contradiction⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
