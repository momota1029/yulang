import Yulang.I146FusedPortReadbackC703
import Yulang.I146ReaderCoverageAndResidualAuditC703

/-! Read a resolved program with only one structural port closer.
The fused checker has exactly the public display/order of the staged
reader, including misses. All prior certified source semantics and
real residual comparisons therefore transfer, without freezing F′. -/
namespace Yulang.I146.C703.FusedReader

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C703.ProgramReader (readDraft checkedCandidates Published)
open Yulang.I146.C703.Masks.Callback (Trace)
open Yulang.I146.C701.FamilyData (Expr)
open Yulang.I146.C698.Shared.IR (flatten)

theorem no_candidate_after_the_last_one_is_neutral (q : Option (Readback (Port n))) :
    q.orElse (fun _ => none) = q := by
  cases q <;> rfl

theorem one_structural_closer_preserves_the_whole_public_readback_function
    (p : Program s n) : views (read p) = views (FixedReader.read p) := by
  cases p with
  | ground i =>
    simp only [read,candidates,FixedReader.read,MaskedReader.extra,FixedReader.extra,List.append_nil]
  | family i =>
    simp only [read,candidates,FixedReader.read,ProgramReader.candidates,MaskedReader.extra,FixedReader.extra,
      List.cons_append,List.nil_append,checkedCandidates,no_candidate_after_the_last_one_is_neutral]
    exact three_structural_port_attempts_can_be_fused_without_changing_public_output i.table i.ast

theorem published_results_depend_only_on_the_public_display_and_port_order
    (p : Program s n) (v : Valuation p) (r q : Readback (Port n))
    (same : view r = view q) (out : Computation) :
    Published p v r out ↔ Published p v q out := by
  have display := congrArg Prod.fst same
  have order := congrArg Prod.snd same
  change r.display = q.display at display
  change r.order = q.order at order
  cases p <;> simp only [Published,Readback.Up,display,order]

def Exact (p : Program s n) : Prop :=
  ∃ r : Readback (Port n), read p = some r ∧ ∀ v out, Typed p v out ↔ Published p v r out

theorem a_checked_staged_result_transfers_to_the_actual_fused_entry
    (p : Program s n) (covered : FixedReader.Exact p) : Exact p := by
  obtain ⟨old,ran,all⟩ := covered
  have same := one_structural_closer_preserves_the_whole_public_readback_function p
  rw [ran] at same
  cases now : read p with
  | none => rw [now] at same; cases same
  | some r =>
    rw [now] at same
    have eq : view r = view old := Option.some.inj same
    exact ⟨r,now,fun v out => (all v out).trans
      (published_results_depend_only_on_the_public_display_and_port_order p v r old eq out).symm⟩

theorem unsupported_typed_source_still_does_not_look_like_a_rejection
    (p : Program s n) (miss : FixedReader.read p = none) : read p = none := by
  have same := one_structural_closer_preserves_the_whole_public_readback_function p
  rw [miss] at same
  cases now : read p with
  | none => rfl
  | some r => rw [now] at same; cases same

variable {n : Nat} {table : List (Yulang.I143.C688.SymbolicCenter.Ref n)}

theorem actual_fused_reader_keeps_the_same_models_of_mixed_callbacks
    (t : Trace table) : Exact (Program.family (s := 1) t.input) :=
  a_checked_staged_result_transfers_to_the_actual_fused_entry _
    (FixedReader.previous_certified_models_keep_the_identical_published_readback _
      (MaskedReader.any_finite_callback_trace_uses_the_single_masked_reader t))

theorem actual_fused_reader_keeps_external_raw_effects_in_the_same_checked_scheme
    (t : Trace table) (e : Expr table)
    (nonempty : flatten (Masks.Fixed.dataNode e).effects ≠ []) :
    Exact (Program.family (s := 1) (Masks.Fixed.input t e)) :=
  a_checked_staged_result_transfers_to_the_actual_fused_entry _
    (FixedReader.a_callback_with_concurrent_raw_data_uses_the_same_checker t e nonempty)

theorem the_same_fused_path_returns_the_annotated_callback :
    Exact (Program.family (s := 1) Yulang.I146.C698.Shared.Assembly.explicitStop) :=
  a_checked_staged_result_transfers_to_the_actual_fused_entry _
    (FixedReader.previous_certified_models_keep_the_identical_published_readback _
      (MaskedReader.no_previously_proved_checked_results_are_lost _
        (ProgramReader.family_models_are_preserved _ ProgramReader.the_annotated_source_is_also_a_generic_family_trace)))

theorem same_numbered_display_and_order_give_the_same_models_at_any_arity
    (r q : Readback (Port n)) (same : view r = view q)
    (s : Nat) (env : Port n → Computation) (out : Computation) :
    r.Up s env out ↔ q.Up s env out := by
  have code : r.display = q.display := congrArg Prod.fst same
  have names : r.order = q.order := congrArg Prod.snd same
  simp only [Readback.Up,code,names]

theorem fused_readback_is_exact_on_the_actually_resumed_packet
    (i : Yulang.I143.C689.SymbolicEntry.Input n)
    (r : Yulang.I144.C695.Receipt (Program.family (s := 1) i))
    (authentic : Yulang.I144.C695.FamilyHandoff.run i = .resumed r)
    (settled : Exact (Program.family (s := 1) i)) :
    ∃ rd, read (Program.family (s := 1) i) = some rd ∧
      ∀ v out, (r.before.Holds v out ↔ Published (Program.family (s := 1) i) v rd out) ∧
        (r.plan.Up v out ↔ Published (Program.family (s := 1) i) v rd out) := by
  obtain ⟨rd,found,meaning⟩ := settled
  refine ⟨rd,found,fun v out => ?_⟩
  have before := (Yulang.I144.C690.Rejection.deferred_models r.before v out).trans (meaning v out)
  exact ⟨before,((Yulang.I144.C695.FamilyHandoff.authentic_models i r authentic).2 v out).symm.trans before⟩

theorem fused_annotated_callback_preserves_the_actual_resume_and_all_arities :
    let i := Yulang.I146.C698.Shared.Assembly.explicitStop
    let p : Program 1 1 := .family i
    ∃ (r : Yulang.I144.C695.Receipt p) (shown : Readback (Port 1)),
      Yulang.I144.C695.FamilyHandoff.start i = .deferred r.before ∧
      Yulang.I144.C695.FamilyHandoff.run i = .resumed r ∧ read p = some shown ∧
      (∀ v out, (r.before.Holds v out ↔ ∃ ρ, shown.Up 1 ρ out) ∧
        (r.plan.Up v out ↔ ∃ ρ, shown.Up 1 ρ out)) ∧
      ∀ arity out,
        (∃ value tail, Core.PresenceGeneration.Comp.le Common.model
          (Yulang.I146.C698.Shared.saturated [71] (.base .unit,Common.rowEmpty) value .unit tail) out) ↔
        ∃ ρ, shown.Up arity ρ out := by
  let i := Yulang.I146.C698.Shared.Assembly.explicitStop
  let p : Program 1 1 := .family i
  obtain ⟨r,old,first,resumed,older,models,arities⟩ := ProgramReader.annotated_callback_retains_the_actual_all_arity_comparison
  have actual : FixedReader.read p = some old :=
    FixedReader.fixed_fallback_does_not_displace_any_previous_checked_result _ _
      (MaskedReader.an_old_checked_result_keeps_priority _ _ older)
  have same := one_structural_closer_preserves_the_whole_public_readback_function p
  rw [actual] at same
  cases now : read p with
  | none => rw [now] at same; cases same
  | some shown =>
    rw [now] at same
    have mdl : view old = view shown := (Option.some.inj same).symm
    have up (s : Nat) (out : Computation) : (∃ ρ, old.Up s ρ out) ↔ ∃ ρ, shown.Up s ρ out :=
      exists_congr (fun ρ => same_numbered_display_and_order_give_the_same_models_at_any_arity _ _ mdl _ ρ _)
    exact ⟨r,shown,first,resumed,now,fun v out => ⟨(models v out).1.trans (up _ _),(models v out).2.trans (up _ _)⟩,
      fun k out => (arities k out).trans (up k out)⟩

end Yulang.I146.C703.FusedReader
