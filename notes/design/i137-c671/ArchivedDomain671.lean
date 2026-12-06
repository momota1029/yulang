import UnchangedNormal671
import Yulang.GeneralDeclarativeI65I74SurfaceA2I136Proof651

namespace Dots.I137.C671.FullArchive
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136

def WithWrittenSyntax (Written : List OriginalFile → OriginalOccurrence → Prop)
    (files : List OriginalFile) (q : OriginalOccurrence) (candidate : Pilot650) : Prop :=
  ResultWritten650 files q candidate ∧
    match candidate with
    | .resolved _ => True
    | .staticRejected _ => Written files q

def DomainWithWrittenSyntax (Written : List OriginalFile → OriginalOccurrence → Prop)
    (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ p s, StaticWritten files q p s ∧
    ((CleanSourceWritten p ∧ ∀ d, ¬MethodFaultWritten s d) ∨
      (Written files q ∧ ∃ d, MethodFaultWritten s d))

theorem replacement_keeps_old_source_and_needs_written_syntax_only_on_diagnostic
    (Written : List OriginalFile → OriginalOccurrence → Prop)
    (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence)
    (sound : gate files q = true → Written files q)
    (o : Pilot650) (accepted : checkWithDiagnosticGuard gate files q o = true) :
    WithWrittenSyntax Written files q o := by
  have h : runWithDiagnosticGuard gate files q = some o := of_decide_eq_true accepted
  have base : runPilot650 files q = some o := by
    cases k : runPilot650 files q with
    | none => simp [runWithDiagnosticGuard,k] at h
    | some candidate =>
      cases candidate with
      | resolved a => simpa [runWithDiagnosticGuard,k] using h
      | staticRejected ds =>
        by_cases g : gate files q = true <;> simp [runWithDiagnosticGuard,k,g] at h
        exact congrArg some h
  have word := check650_reverse files q o (decide_eq_true base)
  refine ⟨word,?_⟩
  cases o with
  | resolved _ => trivial
  | staticRejected ds =>
    apply sound
    cases g : gate files q with
    | false => simp [runWithDiagnosticGuard,base,g] at h
    | true => rfl

/-- Quantification over the original bundle and request only. Syntax
conformance is a premise on the fixed implementation, not an additional
object that may be supplied to or substituted in an individual report. -/
theorem archived_domain_equivalence_from_fixed_gate_relation
    (Written : List OriginalFile → OriginalOccurrence → Prop)
    (gate : List OriginalFile → OriginalOccurrence → Bool)
    (files : List OriginalFile) (q : OriginalOccurrence)
    (guard : gate files q = true ↔ Written files q) :
    DomainWithWrittenSyntax Written files q ↔
      ∃ o, WithWrittenSyntax Written files q o ∧
        checkWithDiagnosticGuard gate files q o = true := by
  constructor
  · rintro ⟨p,s,hp,clean | ⟨written,d,hd⟩⟩
    · obtain ⟨o,orig,base⟩ := ((scoped_loaded_method_static_holds650 files q).1 p s hp).mp
        (Or.inl clean.1)
      cases o with
      | staticRejected ds =>
        obtain ⟨_,rs,k,ne,mem,_⟩ := orig
        obtain ⟨u,hu,exactMem⟩ := static_read_forward files q p s hp
        have baseScan := (check650_diagnostic_iff files q ds).mp base
        have same := Option.some.inj (hu.symm.trans baseScan.2)
        cases ds with
        | nil => exact False.elim (ne rfl)
        | cons head tail =>
          have hmem : head ∈ u := by simp [same]
          exact False.elim (clean.2 head ((exactMem head).mp hmem))
      | resolved a =>
        have br : runPilot650 files q = some (.resolved a) := of_decide_eq_true base
        refine ⟨.resolved a,⟨orig,trivial⟩,decide_eq_true ?_⟩
        simp [runWithDiagnosticGuard,br]
    · obtain ⟨ds,scan,mem⟩ := static_read_forward files q p s hp
      have nonempty : ds ≠ [] := by intro z; simpa [z] using (mem d).mpr hd
      cases ds with
      | nil => contradiction
      | cons f fs =>
        have br : runWithDiagnosticGuard gate files q = some (.staticRejected (f::fs)) :=
          (exact_scanner_and_replacement_gate _ _ _ _ _).mpr ⟨scan,guard.mpr written⟩
        have ok : checkWithDiagnosticGuard gate files q (.staticRejected (f::fs)) = true :=
          decide_eq_true br
        exact ⟨_,replacement_keeps_old_source_and_needs_written_syntax_only_on_diagnostic
          Written gate files q guard.mp _ ok,ok⟩
  · rintro ⟨o,⟨result,written⟩,_⟩
    cases o with
    | staticRejected ds =>
      obtain ⟨p,s,h,ne,mem,_⟩ := result
      cases ds with
      | nil => contradiction
      | cons d ds => exact ⟨p,s,h,Or.inr ⟨written,d,(mem d).mp (by simp)⟩⟩
    | resolved a =>
      obtain ⟨p,s,src,r,w,h,noFault,static,source,_,_⟩ := result
      exact ⟨p,s,h,Or.inl ⟨⟨static,src,source⟩,noFault⟩⟩

#print axioms replacement_keeps_old_source_and_needs_written_syntax_only_on_diagnostic
#print axioms archived_domain_equivalence_from_fixed_gate_relation
end Dots.I137.C671.FullArchive
