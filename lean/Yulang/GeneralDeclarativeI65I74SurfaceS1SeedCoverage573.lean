import Yulang.GeneralDeclarativeI65I74SurfaceS1TapeProbe573

set_option maxRecDepth 15000
set_option maxHeartbeats 7500000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
open SurfaceA1Goal570.Positive
open Probe573

private def expectedTop (src : Located Statement) : Top :=
  ⟨⟨src.span,sourceSlice seedFile src.span⟩,headerOf src.value⟩

theorem seed_probe_top_rows_have_two_way_coverage (i : Nat) (t : Top) :
    seedTapeProbe.top[i]? = some t ↔ ∃ src : Located Statement,
      seedFile.statements[i]? = some src ∧ t.raw.span = src.span ∧
        t.header = headerOf src.value ∧ t.raw.bytes = sourceSlice seedFile src.span := by
  have e : seedTapeProbe.top = seedFile.statements.map expectedTop := by decide +kernel
  rw [e,List.getElem?_map]
  constructor
  · intro out
    cases h : seedFile.statements[i]? with
    | none => simp [h] at out
    | some data =>
      have o : expectedTop data = t := by simpa [h] using out
      subst t
      exact ⟨data,rfl,rfl,rfl,rfl⟩
  · rintro ⟨data,seen,span,header,bytes⟩
    rw [seen]
    rcases t with ⟨⟨owned,left⟩,kind⟩
    change owned = data.span at span
    change left = sourceSlice seedFile data.span at bytes
    change kind = headerOf data.value at header
    subst owned; subst left; subst kind
    rfl

theorem seed_probe_recovers_every_addressed_statement (i : Nat) :
    seedTapeProbe.atStatement i = seedFile.statements[i]? := by
  by_cases hi : i < 11
  · have ord : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · have no1 : seedTapeProbe.top[i]? = none := List.getElem?_eq_none (show 11 ≤ i by omega)
    have no2 : seedFile.statements[i]? = none := List.getElem?_eq_none (show 11 ≤ i by omega)
    simp [Tape.atStatement,no1,no2]

private theorem a_fixed_seed_registry_slot (d : Impl) (n : Nat)
    (fact : atStmt seedFile n = some (.implementation d)) (src : Nat) (i : Impl) :
    some (d,n) = some (i,src) ↔
      some n = some src ∧ atStmt seedFile src = some (.implementation i) := by
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl,fact⟩
  · rintro ⟨slot,different⟩
    cases Option.some.inj slot
    have agree := Statement.implementation.inj (Option.some.inj (fact.symm.trans different))
    cases agree
    rfl

theorem seed_probe_registry_keeps_original_slot_and_impl (j source : Nat) (d : Impl) :
    LookupImpl seedFile j source d ↔ seedTapeProbe.registry[j]? = some source ∧
      (seedTapeProbe.atStatement source).map Located.value = some (.implementation d) := by
  rw [seed_probe_recovers_every_addressed_statement]
  change LookupImpl seedFile j source d ↔ seedTapeProbe.registry[j]? = some source ∧
    atStmt seedFile source = some (.implementation d)
  by_cases hi : j < 4
  · have ord : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases ord with rfl|rfl|rfl|rfl
    · exact a_fixed_seed_registry_slot seedImpl0 3 rfl _ _
    · exact a_fixed_seed_registry_slot seedImpl1 4 rfl _ _
    · exact a_fixed_seed_registry_slot seedImpl2 6 rfl _ _
    · exact a_fixed_seed_registry_slot seedImpl3 8 rfl _ _
  · have ns : (registryOrigins seedFile)[j]? = none :=
      List.getElem?_eq_none (show 4 ≤ j by omega)
    have nt : seedTapeProbe.registry[j]? = none :=
      List.getElem?_eq_none (show 4 ≤ j by omega)
    simp [LookupImpl,ns,nt]

theorem seed_probe_gap_bytes_are_all_actual_lf (i : Nat) (h : i ≤ seedFile.statements.length) :
    seedTapeProbe.gaps[i]? = some (sourceSlice seedFile (seedTapeProbe.gapSpan i)) ∧
      (sourceSlice seedFile (seedTapeProbe.gapSpan i)).all (· == 10) = true := by
  change i ≤ 11 at h
  have ord : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.ProbeExact573
