import ProducerEvidence658
import FallbackExtension657

open C657Fallback C658
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- Names the same original frontier, static scope and callback in both
relations, even when materialized independently. -/
theorem common_fallback_producer_front658 {files : List OriginalFile}
    {q : OriginalOccurrence} {r : OriginalElection} {p : UpperProducer655}
    (fallback : ClosedLiteralFallbackWritten657 files q r)
    (prod : AuthoredProducerAt files q p) :
    ∃ f st row, FrontierWritten655 files q f ∧ UpperStaticWritten655 files f.entry q st ∧
      BoundRowWritten655 f.entry st.terminal row ∧ UpperProducerWritten655 f.entry st.terminal row p ∧
      st.faults = [] ∧ ∃ fld, st.terminal.receiver = .field fld ∧ fld.field ≠ st.terminal.parts.method := by
  obtain ⟨f,st,fld,row,_,_,front,sc,kind,clean,miss,arg,_,_,_⟩ := fallback
  obtain ⟨f',st',row',front',sc',arg',older⟩ := prod
  have ff : f' = f := Option.some.inj (((frontier_exact655 _ _ _).mpr front').symm.trans
    ((frontier_exact655 _ _ _).mpr front))
  subst f'
  have ss : st' = st := Option.some.inj (((upper_static_exact655 _ _ _ _).mpr sc').symm.trans
    ((upper_static_exact655 _ _ _ _).mpr sc))
  subst st'
  have rr : row' = row := Option.some.inj (((bound_row_exact655 _ _ _).mpr arg').symm.trans
    ((bound_row_exact655 _ _ _).mpr arg))
  subst row'
  exact ⟨f,st,row,front,sc,arg,older,clean,fld,kind,miss⟩

structure Report658 where
  result : ExtendedFallback657
  retained : Option ProducerEvidence
  deriving DecidableEq, Repr

def runReport (files : List OriginalFile) (q : OriginalOccurrence) : Option Report658 := do
  let verdict ← runExtendedFallback657 files q
  return ⟨verdict,match verdict with
    | .previous _ => none
    | .literalFallback .. => readEvidence files q⟩

def OptionalEvidenceWritten (files : List OriginalFile) (q : OriginalOccurrence) :
    Option ProducerEvidence → Prop
  | none => ∀ p, ¬ AuthoredProducerAt files q p
  | some e => EvidenceWritten files q e

theorem optional_evidence_exact658 (files : List OriginalFile) (q : OriginalOccurrence)
    (e : Option ProducerEvidence) :
    readEvidence files q = e ↔ OptionalEvidenceWritten files q e := by
  cases e with
  | some e => exact evidence_exact658 _ _ _
  | none =>
    constructor
    · intro absent p origin
      obtain ⟨e,_,_,has⟩ := evidence_total_on_authored_producer658 origin
      rw [absent] at has
      contradiction
    · intro absence
      cases ok : readEvidence files q with
      | none => rfl
      | some e => exact False.elim (absence e.producer ((evidence_exact658 _ _ _).mp ok).1)

def ReportWritten (files : List OriginalFile) (q : OriginalOccurrence) (r : Report658) : Prop :=
  ExtendedFallbackWritten657 files q r.result ∧
    match r.result with
    | .previous _ => r.retained = none
    | .literalFallback .. => OptionalEvidenceWritten files q r.retained

theorem report_exact658 (files : List OriginalFile) (q : OriginalOccurrence) (r : Report658) :
    runReport files q = some r ↔ ReportWritten files q r := by
  cases r with
  | mk result retained =>
    cases result with
    | previous v =>
      constructor
      · intro h
        obtain ⟨x,ran,res⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj res
        exact ⟨(extended_fallback_exact657 _ _ _).mp ran,rfl⟩
      · rintro ⟨written,none⟩
        have ran := (extended_fallback_exact657 _ _ _).mpr written
        cases none
        simp [runReport,ran]
    | literalFallback r member =>
      constructor
      · intro h
        obtain ⟨x,ran,res⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj res
        exact ⟨(extended_fallback_exact657 _ _ _).mp ran,
          (optional_evidence_exact658 _ _ _).mp rfl⟩
      · rintro ⟨written,profile⟩
        have ran := (extended_fallback_exact657 _ _ _).mpr written
        have e := (optional_evidence_exact658 _ _ _).mpr profile
        simp [runReport,ran,e]

/-- Forgetting the extension recovers the whole earlier classifier,
including its genuine static failures and lack of producer. -/
theorem report_erases658 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runReport files q).map Report658.result = runExtendedFallback657 files q := by
  cases trace : runExtendedFallback657 files q <;> simp [runReport,trace]

#print axioms common_fallback_producer_front658
#print axioms optional_evidence_exact658
#print axioms report_exact658
#print axioms report_erases658
end C658
