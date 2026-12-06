import FrozenStatic670
import OriginalSubmission670

namespace Dots.I137.C670
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133 (MethodFault runPilot650 readMethodFaults)
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136 (runPilot651 checkPilot651 occurrenceGuard)


def asOriginal (f : OriginalPayload) : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.OriginalFile :=
  ⟨f.file, f.bytes.toByteArray⟩

def asQuery (q : OccurrenceQuery) : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.OriginalOccurrence :=
  ⟨q.file,q.ordinal⟩

def asSite (x : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.FileSite) : LexicalSite :=
  ⟨x.path,x.row,⟨x.lo,x.hi⟩⟩

def frozenPack (files : List OriginalPayload) (q : OccurrenceQuery) : Option Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.PackedEntry :=
  Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.lexicalPack (files.map asOriginal) (asQuery q)

def archivedSites (files : List OriginalPayload) (q : OccurrenceQuery) : List LexicalSite :=
  (frozenPack files q).toList.map (fun p => asSite p.call)

def withArchivedSites (sourcePort : FrontEnd Product) (q : OccurrenceQuery) : FrontEnd Product :=
  {sourcePort with pack := fun files => archivedSites files q}

theorem archive_has_requested_coordinates (files : List OriginalPayload) (q : OccurrenceQuery)
    (p : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.PackedEntry) (h : frozenPack files q = some p) :
    p.call.path = q.file ∧ p.call.row = q.ordinal := by
  unfold frozenPack Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.lexicalPack at h
  obtain ⟨entry,_,a⟩ := Option.bind_eq_some_iff.mp h
  unfold Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.packEntry at a
  obtain ⟨rows,_,r⟩ := Option.bind_eq_some_iff.mp a
  split at r
  · have eq := Option.some.inj r
    cases eq
    exact ⟨rfl,rfl⟩
  · contradiction

theorem archived_sites_exact (files : List OriginalPayload) (q : OccurrenceQuery)
    (site : LexicalSite) :
    sourceSite (archivedSites files q) q = some site ↔
      ∃ p, frozenPack files q = some p ∧ site = asSite p.call := by
  cases w : frozenPack files q with
  | none => simp [archivedSites,w,sourceSite,sitesFor]
  | some p =>
    obtain ⟨rq,rn⟩ := archive_has_requested_coordinates files q p w
    simp [archivedSites,w,sourceSite,sitesFor,asSite,rq,rn,eq_comm]

/-- This is an executable projection of frozen I133/I136 onto their
static-rejection branch only. It does not run the C648 resolver or cast
normal results to the local model. -/
def frozenFaults (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option (List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :=
  Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.readMethodFaults (files.map asOriginal) (asQuery q)

def frozenStaticOnly (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option (Reply Unit Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :=
  (frozenFaults files q).bind
    (fun fs => if fs.isEmpty then none else some (.diagnostic fs))

def frozen651StaticOnly (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option (Reply Unit Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :=
  if Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136.occurrenceGuard (files.map asOriginal) (asQuery q) then
    frozenStaticOnly files q
  else none

theorem frozen650_static_exact (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs : List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :
    frozenStaticOnly files q = some (.diagnostic fs) ↔
      frozenFaults files q = some fs ∧ fs ≠ [] := by
  unfold frozenStaticOnly
  cases h : frozenFaults files q with
  | none => simp
  | some ds =>
    cases ds with
    | nil =>
      simp
    | cons d ds =>
      simp
      exact fun same => same ▸ List.cons_ne_nil d ds

theorem frozen651_static_exact (files : List OriginalPayload) (q : OccurrenceQuery)
    (fs : List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :
    frozen651StaticOnly files q = some (.diagnostic fs) ↔
      frozenFaults files q = some fs ∧ fs ≠ [] ∧
      Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136.occurrenceGuard (files.map asOriginal) (asQuery q) = true := by
  by_cases yes : Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I136.occurrenceGuard (files.map asOriginal) (asQuery q) = true
  · simp [frozen651StaticOnly,yes,frozen650_static_exact]
  · simp [frozen651StaticOnly,yes]

def repairedProjected (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) :
    Option (Reply Unit Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :=
  runOriginal (withArchivedSites port q) frozenStaticOnly files q

def checkProjected (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (candidate : Reply Unit Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) : Bool :=
  checkOriginal (withArchivedSites port q) frozenStaticOnly files q candidate

theorem projected_admission_exact (port : FrontEnd Product) (files : List OriginalPayload)
    (q : OccurrenceQuery) (out : Admitted) :
    OriginalAdmitted (withArchivedSites port q) files q out ↔
      ∃ p raw product, frozenPack files q = some p ∧ out.site = asSite p.call ∧
        OriginalUnique files q.file raw ∧ port.parse files q.file raw = some product ∧
        ProductWritten port product q.file raw out.site out := by
  unfold OriginalAdmitted
  change sitesFor (archivedSites files q) q = [out.site] ∧
    (∃ raw product, OriginalUnique files q.file raw ∧ port.parse files q.file raw = some product ∧
        ProductWritten port product q.file raw out.site out) ↔ _
  rw [← unique_source_site,archived_sites_exact]
  constructor
  · rintro ⟨⟨p,pin,same⟩,raw,product,orig,parsed,written⟩
    exact ⟨p,raw,product,pin,same,orig,parsed,written⟩
  · rintro ⟨p,raw,product,pin,same,orig,parsed,written⟩
    exact ⟨⟨p,pin,same⟩,raw,product,orig,parsed,written⟩

theorem repaired_projected_diagnostic_exact (port : FrontEnd Product)
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.MethodFault) :
    repairedProjected port files q = some (.diagnostic fs) ↔
      frozenFaults files q = some fs ∧ fs ≠ [] ∧
      ∃ p raw product out, frozenPack files q = some p ∧ out.site = asSite p.call ∧
        OriginalUnique files q.file raw ∧ port.parse files q.file raw = some product ∧
        ProductWritten port product q.file raw out.site out := by
  rw [repairedProjected,run_diagnostic_exact,WrittenOutcome,frozen650_static_exact]
  constructor
  · rintro ⟨⟨faults,nonempty⟩,_,out,admitted⟩
    obtain ⟨p,raw,prod,h,same,orig,parsed,w⟩ := (projected_admission_exact _ _ _ _).mp admitted
    exact ⟨faults,nonempty,p,raw,prod,out,h,same,orig,parsed,w⟩
  · rintro ⟨faults,nonempty,p,raw,prod,out,h,same,orig,parsed,w⟩
    exact ⟨⟨faults,nonempty⟩,nonempty,out,
      (projected_admission_exact _ _ _ _).mpr ⟨p,raw,prod,h,same,orig,parsed,w⟩⟩

/-- The exact archived executables are present in the source projection.
Its omitted normal backend cannot affect the static-rejection projection. -/
theorem frozen651_original_diagnostic_and_submission
    (files : List OriginalPayload) (q : OccurrenceQuery) (fs : List MethodFault) :
    (frozen651StaticOnly files q = some (.diagnostic fs) ↔
      runPilot651 (files.map asOriginal) (asQuery q) = some (.staticRejected fs)) ∧
    (frozen651StaticOnly files q = some (.diagnostic fs) ↔
      checkPilot651 (files.map asOriginal) (asQuery q) (.staticRejected fs) = true) := by
  have r : frozen651StaticOnly files q = some (.diagnostic fs) ↔
      runPilot651 (files.map asOriginal) (asQuery q) = some (.staticRejected fs) := by
    unfold frozen651StaticOnly frozenStaticOnly frozenFaults runPilot651 runPilot650
    cases h : readMethodFaults (files.map asOriginal) (asQuery q) with
    | none => simp
    | some ds =>
      cases ds with
      | nil =>
        cases Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.runPilot648
          (files.map asOriginal) (asQuery q) <;> simp
      | cons d ds =>
        by_cases has : occurrenceGuard (files.map asOriginal) (asQuery q) = true <;>
          simp [has]
  exact ⟨r,by simp only [checkPilot651,decide_eq_true_eq]; exact r⟩

theorem projected_check_matches_repaired_execution
    (port : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery)
    (out : Reply Unit MethodFault) :
    checkProjected port files q out = true ↔ repairedProjected port files q = some out := by
  simp [checkProjected,repairedProjected,checkOriginal]

#print axioms archive_has_requested_coordinates
#print axioms archived_sites_exact
#print axioms frozen650_static_exact
#print axioms frozen651_static_exact
#print axioms projected_admission_exact
#print axioms repaired_projected_diagnostic_exact
#print axioms frozen651_original_diagnostic_and_submission
#print axioms projected_check_matches_repaired_execution
end Dots.I137.C670
