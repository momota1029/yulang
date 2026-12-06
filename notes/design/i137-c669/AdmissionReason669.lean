import FullSubmission669

namespace Dots.I137.C669
open Dots.I137.C668 Dots.I137.C666 Dots.I137.C667.Mask

/-- Statuses for the narrow modeled adapter, not user-facing language errors.
A raw spelling rejection is independent of missing native evidence. -/
inductive FullGateFailure where
  | originalNotUnique
  | rejectedSpelling
  | lexicalSiteNotUnique
  | snapshotUnavailable
  | treeDoesNotMatch
  | windowDoesNotMatch
  deriving Repr, DecidableEq

def diagnoseFull (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired) :
    Except FullGateFailure FullLocated :=
  match uniqueOriginal files q.file with
  | none => .error .originalNotUnique
  | some raw =>
    match fullCall raw with
    | none => .error .rejectedSpelling
    | some _ =>
      match sourceSite x.packSites q with
      | none => .error .lexicalSiteNotUnique
      | some site =>
        match acquire x.parse x.roots x.recoveries with
        | none => .error .snapshotUnavailable
        | some snap =>
          match checkFullCall q.file raw snap with
          | none => .error .treeDoesNotMatch
          | some call =>
            if site.window = call.physical.window then .ok ⟨site,call⟩
            else .error .windowDoesNotMatch

def diagnoseOk (r : Except FullGateFailure FullLocated) : Option FullLocated :=
  match r with | .ok t => some t | .error _ => none

theorem success_implies_raw (file : String) (raw : Bytes)
    (snap : OriginalWindowGuard.Observation) (call : FullCall)
    (cert : checkFullCall file raw snap = some call) : fullCall raw = some call :=
  (full_call_exact _ _).mpr ((check_full_call_exact _ _ _ _).mp cert).1

theorem rejected_spelling_exact (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired) :
    diagnoseFull files q x = .error .rejectedSpelling ↔
      ∃ raw, OriginalUnique files q.file raw ∧ ¬ ∃ call, FullWritten raw call := by
  unfold diagnoseFull
  cases present : uniqueOriginal files q.file with
  | none => simp only [Except.error.injEq,reduceCtorEq,← unique_original_iff,present,reduceCtorEq,false_and,exists_const]
  | some raw =>
    have k : (∃ call, FullWritten raw call) ↔ (fullCall raw).isSome = true := by
      simp only [← full_call_exact,Option.isSome_iff_exists]
    simp only [← unique_original_iff,present,Option.some.injEq,exists_eq_left',k]
    cases w : fullCall raw with
    | none => simp [Option.isSome]
    | some c =>
      cases s : sourceSite x.packSites q with
      | none => simp [Option.isSome]
      | some site =>
        cases a : acquire x.parse x.roots x.recoveries with
        | none => simp [Option.isSome]
        | some snap =>
          cases h : checkFullCall q.file raw snap with
          | none => simp [h,Option.isSome]
          | some c' =>
            by_cases yes : site.window = c'.physical.window <;> simp [h,yes,Option.isSome]

theorem diagnosed_success_exact (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired) :
    diagnoseOk (diagnoseFull files q x) = acquireFull files q x := by
  unfold diagnoseFull acquireFull
  cases present : uniqueOriginal files q.file with
  | none => simp [diagnoseOk]
  | some raw =>
    cases src : sourceSite x.packSites q with
    | none => cases w : fullCall raw <;> simp [w,diagnoseOk]
    | some site =>
      cases obs : acquire x.parse x.roots x.recoveries with
      | none => cases w : fullCall raw <;> simp [w,diagnoseOk]
      | some snap =>
        cases checked : checkFullCall q.file raw snap with
        | none => cases w : fullCall raw <;> simp [w,checked,diagnoseOk]
        | some call =>
          have w := success_implies_raw _ _ _ _ checked
          by_cases equal : site.window = call.physical.window <;> simp [w,checked,equal,diagnoseOk]

theorem no_snapshot_known_valid_spelling (files : List OriginalPayload) (q : OccurrenceQuery)
    (x : Acquired) (raw : Bytes) (call : FullCall) (site : LexicalSite)
    (sameRaw : OriginalUnique files q.file raw) (valid : FullWritten raw call)
    (sameSite : sitesFor x.packSites q = [site])
    (missing : acquire x.parse x.roots x.recoveries = none) :
    diagnoseFull files q x = .error .snapshotUnavailable := by
  simp [diagnoseFull,(unique_original_iff _ _ _).mpr sameRaw,(full_call_exact _ _).mpr valid,
    (unique_source_site _ _ _).mpr sameSite,missing]

#print axioms success_implies_raw
#print axioms rejected_spelling_exact
#print axioms diagnosed_success_exact
#print axioms no_snapshot_known_valid_spelling

end Dots.I137.C669
