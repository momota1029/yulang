import Yulang.GeneralDeclarativeI65I74G17LiteralEpisode531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open PendingAssociated434 (Wire Replay434 replay434 R17 exactPendingTrace434)
open Checker408 (Problem)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open StructuralWhere428 (namedTraceWrites428)

def readLiteralPending531 (p : Problem) (w : Wire) : Option ScopedReport531 :=
  if checkRawDemandCycle496 p.state.core.current.ordinary p.root.demand then none else
    (replay434 p w).map (fun o => exactReport531 p.state p.root (literalEpisodeTape531 o.original) 0)

theorem literal_pending_entry_reads_only_the_actual_original_C434_scope531
    (p : Problem) (w : Wire) (report : ScopedReport531) :
    readLiteralPending531 p w = some report ↔
       ∃ o : Replay434 p, replay434 p w = some o ∧
         report = exactReport531 p.state p.root (literalEpisodeTape531 o.original) 0 := by
  constructor
  · intro yes
    unfold readLiteralPending531 at yes
    split at yes
    · contradiction
    · obtain ⟨o,seen,exact⟩ := Option.map_eq_some_iff.mp yes
      exact ⟨o,seen,exact.symm⟩
  · rintro ⟨o,seen,rfl⟩
    have safe : checkRawDemandCycle496 p.state.core.current.ordinary p.root.demand = false := by
      cases h : checkRawDemandCycle496 p.state.core.current.ordinary p.root.demand with
      | false => rfl
      | true => exact (o.rootSafe ((check_raw_demand_cycle_exact496 ..).mp h)).elim
    simp [readLiteralPending531,safe,seen]

theorem successful_read_is_pending_without_emitting_or_selecting_a_child531
    {p : Problem} {w : Wire} {r : ScopedReport531} (read : readLiteralPending531 p w = some r) :
    r.verdict = .genuinePending ∧ r.shape = some .insideCycle ∧
      ∃ t : SourceTrace R17.named426 p.state p.root .pending none, namedTraceWrites428 t = [] := by
  obtain ⟨o,_,rfl⟩ := (literal_pending_entry_reads_only_the_actual_original_C434_scope531 ..).mp read
  have h := checked_literal_episode_is_exactly_inside_a_real_cycle531 o.original o.rootSafe
  exact ⟨h.1,h.2,exactPendingTrace434 o,rfl⟩

theorem unfiltered_raw_guard_precedes_even_the_old_literal_read531
    (p : Problem) (w : Wire) (bad : RootCycle p.state p.root) :
    readLiteralPending531 p w = none := by
  have h : checkRawDemandCycle496 p.state.core.current.ordinary p.root.demand = true :=
    (check_raw_demand_cycle_exact496 ..).mpr bad
  simp [readLiteralPending531,h]

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
