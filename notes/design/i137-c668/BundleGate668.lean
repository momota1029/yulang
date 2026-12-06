import IfElseTape668

namespace Dots.I137.C668
open Dots.I137.C666 Dots.I137.C667.Mask

structure OriginalPayload where
  file : String
  bytes : List UInt8
  deriving DecidableEq, Repr

def matching (files : List OriginalPayload) (path : String) : List OriginalPayload :=
  files.filter (fun f => f.file == path)

def uniqueOriginal (files : List OriginalPayload) (path : String) : Option (List UInt8) :=
  match matching files path with
  | [entry] => some entry.bytes
  | _ => none

def OriginalUnique (files : List OriginalPayload) (path : String) (bytes : List UInt8) : Prop :=
  matching files path = [⟨path,bytes⟩]

theorem unique_original_iff (files : List OriginalPayload) (path : String) (bytes : List UInt8) :
    uniqueOriginal files path = some bytes ↔ OriginalUnique files path bytes := by
  unfold uniqueOriginal OriginalUnique
  cases h : matching files path with
  | nil => simp
  | cons f tail =>
    cases tail with
    | nil =>
      have a : f.file = path := by
        have m : f ∈ matching files path := by simp [h]
        exact beq_iff_eq.mp (List.mem_filter.mp m).2
      cases f
      subst path
      simp
    | cons x xs => simp

def bindFromBundle (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation) : Option BoundOccurrence := do
  let raw ← uniqueOriginal files q.file
  bindOccurrence sites q raw s

def BundleWritten (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation) (b : BoundOccurrence) : Prop :=
  ∃ raw, OriginalUnique files q.file raw ∧ BoundWritten sites q raw s b

theorem bind_from_bundle_exact (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation) (b : BoundOccurrence) :
    bindFromBundle files sites q s = some b ↔ BundleWritten files sites q s b := by
  simp [bindFromBundle,BundleWritten,Option.bind_eq_some_iff,unique_original_iff,binding_iff]

def gateBundle (files : List OriginalPayload) (sites : List LexicalSite) (q : OccurrenceQuery)
    (s : OriginalWindowGuard.Observation) :
    Option (Reply Successful Fault) → Option (Reply Successful Fault)
  | none => none
  | some (.resolved a) => some (.resolved a)
  | some (.diagnostic fs) => do
    let raw ← uniqueOriginal files q.file
    gateReply sites q raw s (some (.diagnostic fs))

theorem bundle_diagnostic_exact (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (fs : List Fault) :
    gateBundle files sites q s old = some (.diagnostic fs) ↔
      old = some (.diagnostic fs) ∧ fs ≠ [] ∧ ∃ b, BundleWritten files sites q s b := by
  cases old with
  | none => simp [gateBundle]
  | some prior =>
    cases prior with
    | resolved a => simp [gateBundle]
    | diagnostic old =>
      change (uniqueOriginal files q.file).bind
        (fun raw => gateReply (Successful := Successful) sites q raw s (some (.diagnostic old))) =
          some (.diagnostic fs) ↔ _
      simp only [Option.bind_eq_some_iff,gate_reply_exact,GateWritten,
        Option.some.injEq,Reply.diagnostic.injEq,unique_original_iff,BundleWritten]
      constructor
      · rintro ⟨raw,based,rfl,nonempty,b,witness⟩
        exact ⟨rfl,nonempty,b,raw,based,witness⟩
      · rintro ⟨rfl,nonempty,b,raw,based,witness⟩
        exact ⟨raw,based,rfl,nonempty,b,witness⟩

theorem bundle_resolution_preserved (files : List OriginalPayload) (sites : List LexicalSite)
    (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (a : Successful) :
    gateBundle files sites q s old = some (.resolved a) ↔ old = some (.resolved a) := by
  cases old with
  | none => simp [gateBundle]
  | some prior =>
    cases prior with
    | resolved bound => simp [gateBundle]
    | diagnostic old =>
      simp [gateBundle,Option.bind_eq_some_iff,never_changes_normal_route]

/-- Local occurrence checking uses only exact-query path occurrences and
does not distinguish bundles that agree on that filtered list. The old
static scan, site catalogue and CST acquisition are not proved invariant. -/
theorem gate_ignores_unselected_payloads (files other : List OriginalPayload)
    (sites : List LexicalSite) (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault))
    (matchingEq : matching files q.file = matching other q.file) :
    gateBundle files sites q s old = gateBundle other sites q s old := by
  cases old with
  | none => rfl
  | some p =>
    cases p <;> simp [gateBundle,uniqueOriginal,matchingEq]

theorem no_new_diagnostic_from_duplicate_path (files : List OriginalPayload)
    (sites : List LexicalSite) (q : OccurrenceQuery) (s : OriginalWindowGuard.Observation)
    (old : Option (Reply Successful Fault)) (fs : List Fault)
    (ambiguous : 1 < (matching files q.file).length) :
    gateBundle files sites q s old ≠ some (.diagnostic fs) := by
  intro h
  obtain ⟨_,_,b,raw,based,_⟩ := (bundle_diagnostic_exact _ _ _ _ _ _).mp h
  simp [OriginalUnique] at based
  simp [based] at ambiguous

#print axioms unique_original_iff
#print axioms bind_from_bundle_exact
#print axioms bundle_diagnostic_exact
#print axioms bundle_resolution_preserved
#print axioms gate_ignores_unselected_payloads
#print axioms no_new_diagnostic_from_duplicate_path

end Dots.I137.C668
