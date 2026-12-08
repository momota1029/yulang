import Yulang.I146MaskedCallbackOldBoundaryC703

/-! Add the structural mask fallback after all previously checked cases.
This is an internal reader; failure is not classification or rejection.
The user-facing scheme syntax is exactly the existing public syntax. -/
namespace Yulang.I146.C703.MaskedReader

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I146.C698.Shared (Readback)
open Yulang.I146.C698.Shared.Assembly (Draft Port)
open Yulang.I146.C703.ProgramReader (Published checkedCandidates readDraft)

def extra : Program s n → List (Unit → Option (Draft n))
  | .ground _ => []
  | .family x => [fun _ => Masks.draft x.table x.ast]

def read (p : Program s n) : Option (Readback (Port n)) :=
  checkedCandidates (ProgramReader.candidates p ++ extra p)

theorem candidates_append
    (a b : List (Unit → Option (Draft n))) :
    checkedCandidates (a++b) =
      (checkedCandidates a).orElse (fun _ => checkedCandidates b) := by
  induction a with
  | nil => rfl
  | cons d ds ih =>
    change (readDraft (d ())).orElse (fun _ => checkedCandidates (ds++b)) =
      ((readDraft (d ())).orElse (fun _ => checkedCandidates ds)).orElse (fun _ => checkedCandidates b)
    rw [ih]
    cases readDraft (d ()) <;> rfl

theorem an_old_checked_result_keeps_priority
    (p : Program s n) (r : Readback (Port n)) (already : ProgramReader.read p = some r) :
    read p = some r := by
  change checkedCandidates (ProgramReader.candidates p) = some r at already
  simp only [read,candidates_append,already,Option.orElse]

theorem group_miss_uses_the_same_checker_on_the_actual_masked_draft
    (i : SymbolicEntry.Input n) (old : ProgramReader.read (Program.family (s := s) i) = none) :
    read (Program.family (s := s) i) = Masks.Callback.readback i.table i.ast := by
  change checkedCandidates (ProgramReader.candidates (Program.family (s := s) i)) = none at old
  simp only [read,candidates_append,old,Option.orElse,extra,checkedCandidates]
  change (readDraft (Masks.draft i.table i.ast)).orElse (fun _ => none) =
    readDraft (Masks.draft i.table i.ast)
  cases readDraft (Masks.draft i.table i.ast) <;> rfl

def Exact (p : Program s n) : Prop :=
  ∃ r : Readback (Port n), read p = some r ∧ ∀ v out, Typed p v out ↔ Published p v r out

theorem no_previously_proved_checked_results_are_lost
    (p : Program s n) (old : ProgramReader.Exact p) : Exact p := by
  obtain ⟨r,ran,all⟩ := old
  exact ⟨r,an_old_checked_result_keeps_priority p r ran,all⟩

variable {n : Nat} {table : Yulang.I145.C697.Emitter.Table n}

theorem any_finite_callback_trace_uses_the_single_masked_reader
    (p : Masks.Callback.Trace table) : Exact (Program.family (s := 1) p.input) := by
  by_cases uniform : ∃ key, Masks.Callback.Uniform p key
  · obtain ⟨key,every⟩ := uniform
    let old := Masks.Callback.classifyUniform p key every
    have eq : old.input = p.input := by
      have same := Masks.Callback.homogeneous_trace_is_the_unchanged_resolved_source p key every
      change SymbolicEntry.Input.mk table (.lam old.ast) = SymbolicEntry.Input.mk table (.lam p.ast)
      change old.ast = p.ast at same
      rw [same]
    rw [← eq]
    apply no_previously_proved_checked_results_are_lost
    exact ProgramReader.family_models_are_preserved _
      (FamilyReader.shared_family_reader_preserves_every_same_mask_callback_case old)
  · have miss : ProgramReader.read (Program.family (s := 1) p.input) = none := by
      rw [ProgramReader.there_is_one_checked_family_route]
      change FamilyReader.readback table p.input.ast = none
      simp [FamilyReader.readback,Masks.Callback.old_mixed_mask_miss_is_due_to_grouping_not_to_source_rejection p uniform]
    obtain ⟨r,got,all⟩ := Masks.Callback.arbitrary_masked_callback_trace_has_one_exact_public_result p
    exact ⟨r,(group_miss_uses_the_same_checker_on_the_actual_masked_draft p.input miss).trans got,all⟩

end Yulang.I146.C703.MaskedReader
