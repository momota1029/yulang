import Yulang.I146FusedAnnotatedScopeC703

/-! Provisional I-147 handoff for already source-certified scopes.
Only a successful independent source certificate reaches the fused
checked reader. This is not the fixed exterior or the final fragment. -/
namespace Yulang.I146.C703.ResumePilot

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed Valuation Scheme Outcome Residual)
open Yulang.I144.C690.Rejection (deferred_models outcome_refutation)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C700.Certified (groundScheme prepare negative negative_models)
open Yulang.I146.C700.Profile (sourceProfile actual_data_first_total_exact)
open Yulang.I146.C701.FamilyData (indexedScheme indexed_scheme_exact)
open Yulang.I146.C703.ProgramReader (Published)

def admittedScope : Program s n → Bool
  | .ground i => sourceProfile i
  | .family i => Yulang.I146.C701.Callback.membership i || Yulang.I146.C701.Send.alignmentTest i

theorem certified_send_uses_the_actual_fused_run
    (i : SymbolicEntry.Input n) (h : Yulang.I146.C701.Send.alignmentTest i = true) :
    FusedReader.Exact (Program.family (s := 1) i) := by
  obtain ⟨a,cert⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨same,_,found,hit⟩ := (SymbolicEntry.discover_exact i a).mp cert
  let p : Yulang.I146.C701.Send.Sites i.table := ⟨a.sites.request,a.sites.handler,a.active,found,hit⟩
  have ident : p.input = i := by
    cases i
    simp only [Yulang.I146.C701.Send.Sites.input,p,SymbolicEntry.Input.mk.injEq,true_and]
    exact same.symm
  rw [← ident]
  apply FusedReader.a_checked_staged_result_transfers_to_the_actual_fused_entry
  apply FixedReader.previous_certified_models_keep_the_identical_published_readback
  apply MaskedReader.no_previously_proved_checked_results_are_lost
  exact ProgramReader.family_models_are_preserved _ (FamilyReader.shared_family_reader_covers_arbitrary_alignment_sites p)

theorem source_guard_has_a_real_exact_fused_scheme
    (p : Program s n) (source : admittedScope p = true) : FusedReader.Exact p := by
  cases p with
  | ground i =>
    obtain ⟨r,hit,models⟩ := actual_data_first_total_exact (n := n) i (show sourceProfile i = true from source)
    apply FusedReader.a_checked_staged_result_transfers_to_the_actual_fused_entry
    apply FixedReader.previous_certified_models_keep_the_identical_published_readback
    apply MaskedReader.no_previously_proved_checked_results_are_lost
    exact ⟨r,(ProgramReader.no_extra_ground_case_is_enabled i).trans hit,fun _ out => models out⟩
  | family i =>
    rcases Bool.or_eq_true_iff.mp source with callback | send
    · obtain ⟨_,p,eq⟩ := (Yulang.I146.C701.Callback.membership_is_source_only i).mp callback
      have got := ProgramReader.family_models_are_preserved _
        (FamilyReader.shared_family_reader_preserves_every_same_mask_callback_case p)
      have transport := FusedReader.a_checked_staged_result_transfers_to_the_actual_fused_entry _
        (FixedReader.previous_certified_models_keep_the_identical_published_readback _
          (MaskedReader.no_previously_proved_checked_results_are_lost _ got))
      rw [eq] at transport
      exact transport
    · exact certified_send_uses_the_actual_fused_run i send

def package (p : Program s n) (r : Readback (Port n))
    (valid : ∀ v out, Typed p v out ↔ Published p v r out) : Scheme p :=
  match p with
  | .ground i => groundScheme i r (valid ())
  | .family i => indexedScheme i r valid

theorem packaging_does_not_change_the_independent_model_set
    (p : Program s n) (r : Readback (Port n))
    (meaning : ∀ v out, Typed p v out ↔ Published p v r out)
    (v : Valuation p) (out : Computation) :
    Typed p v out ↔ (package p r meaning).Up v out := by
  cases p with
  | ground i => cases v; exact meaning () out
  | family i => exact indexed_scheme_exact i r meaning v out

def actualScheme (p : Program s n) (source : admittedScope p = true) : Scheme p :=
  match h : FusedReader.read p with
  | some r => package p r (by
      obtain ⟨q,ran,models⟩ := source_guard_has_a_real_exact_fused_scheme p source
      rw [h] at ran
      obtain rfl := Option.some.inj ran.symm
      exact models)
  | none => False.elim (by
      obtain ⟨q,ran,_⟩ := source_guard_has_a_real_exact_fused_scheme p source
      rw [h] at ran
      cases ran)

theorem actual_scheme_readout_preserves_all_models
    (p : Program s n) (source : admittedScope p = true) (v : Valuation p) (out : Computation) :
    Typed p v out ↔ (actualScheme p source).Up v out := by
  unfold actualScheme
  split
  · exact packaging_does_not_change_the_independent_model_set _ _ _ _ _
  · rename_i failed
    obtain ⟨_,ran,_⟩ := source_guard_has_a_real_exact_fused_scheme p source
    rw [failed] at ran
    cases ran

def start (p : Program s n) : Outcome p := prepare p

def resume (p : Program s n) (incoming : Outcome p) : Outcome p :=
  match incoming with
  | .deferred r =>
    if inScope : admittedScope p = true then .returned [actualScheme p inScope]
    else if refuted : negative p = true then .rejected (negative_models p refuted)
    else .deferred r
  | result => result

def run (p : Program s n) : Outcome p := resume p (start p)

theorem previously_returned_actual_residual_reaches_the_certified_scheme
    (p : Program s n) (h : admittedScope p = true) :
    let prior := Yulang.I144.C690.EntryPoint.original p
    start p = .deferred prior ∧ run p = .returned [actualScheme p h] ∧
      ∀ v out, prior.Holds v out ↔ (actualScheme p h).Up v out := by
  exact ⟨rfl,by simp [run,start,prepare,resume,h],fun v out =>
    (deferred_models _ v out).trans (actual_scheme_readout_preserves_all_models p h v out)⟩

theorem a_typed_miss_keeps_its_exact_incoming_packet
    (p : Program s n) (r : Residual p) (miss : admittedScope p = false)
    (v : Valuation p) (out : Computation) (meaning : r.Holds v out) :
    resume p (.deferred r) = .deferred r := by
  have notRefuted : negative p ≠ true := fun h =>
    negative_models p h v out ((deferred_models r v out).mp meaning)
  simp [resume,miss,notRefuted]

theorem a_rejection_is_backed_by_a_separate_semantic_refutation
    (p : Program s n) (rejected : (run p).isRejected = true) (v : Valuation p) (out : Computation) :
    ¬ Typed p v out :=
  outcome_refutation (run p) rejected v out

end Yulang.I146.C703.ResumePilot
