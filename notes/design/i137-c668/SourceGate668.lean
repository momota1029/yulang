import HeldCapture668

namespace Dots.I137.C668

structure Acquired where
  packSites : List LexicalSite
  parse : HeldParse
  roots : RootCapture
  recoveries : RecoveryCapture

def AcquiredWritten (files : List OriginalPayload) (q : OccurrenceQuery) (x : Acquired) : Prop :=
  ∃ s b, CaptureWritten x.parse x.roots x.recoveries s ∧ BundleWritten files x.packSites q s b

/-- The obligation between an independent grammar relation and actual
same-parse acquisition, not a proved correctness statement about yu-syntax.
In particular the source relation has no checker, receipt or roster as an
input. `obtain` would be a trusted original-source procedure. -/
def AcquisitionContract
    (occurs : List OriginalPayload → OccurrenceQuery → Prop)
    (obtain : List OriginalPayload → OccurrenceQuery → Option Acquired) : Prop :=
  ∀ files q, occurs files q ↔ ∃ x, obtain files q = some x ∧ AcquiredWritten files q x

def runSourceGate
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) : Option (Reply Successful Fault) :=
  match old files q with
  | none => none
  | some (.resolved x) => some (.resolved x)
  | some (.diagnostic fs) => do
    let receipt ← fetch files q
    replayHeld files receipt.packSites q receipt.parse receipt.roots
      receipt.recoveries (some (.diagnostic fs))

theorem source_gate_resolved_exact
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (output : Successful) :
    runSourceGate old fetch files q = some (.resolved output) ↔
      old files q = some (.resolved output) := by
  cases h : old files q with
  | none => simp [runSourceGate,h]
  | some result =>
    cases result with
    | resolved x => simp [runSourceGate,h]
    | diagnostic fs =>
      cases e : fetch files q with
      | none => simp [runSourceGate,h,e]
      | some receipt =>
        by_cases empty : fs.isEmpty = true
        · simp [runSourceGate,h,e,replayHeld,gateBundle,gateReply,empty]
        · cases got : acquire receipt.parse receipt.roots receipt.recoveries with
          | none => simp [runSourceGate,h,e,replayHeld,got]
          | some out =>
            cases unique : uniqueOriginal files q.file with
            | none => simp [runSourceGate,h,e,replayHeld,gateBundle,unique]
            | some data =>
              simp [runSourceGate,h,e,replayHeld,got,gateBundle,unique,never_changes_normal_route]

theorem source_gate_diagnostic_exact_under_acquisition
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (occurs : List OriginalPayload → OccurrenceQuery → Prop)
    (contract : AcquisitionContract occurs fetch)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : List Fault) :
    runSourceGate old fetch files q = some (.diagnostic out) ↔
      old files q = some (.diagnostic out) ∧ out ≠ [] ∧ occurs files q := by
  cases h : old files q with
  | none => simp [runSourceGate,h]
  | some result =>
    cases result with
    | resolved a => simp [runSourceGate,h]
    | diagnostic fs =>
      rw [contract]
      constructor
      · intro pass
        have an : (fetch files q).bind (fun x => replayHeld (Successful := Successful) files x.packSites q
          x.parse x.roots x.recoveries (some (.diagnostic fs))) = some (.diagnostic out) := by
          simpa [runSourceGate,h] using pass
        obtain ⟨x,fx,got⟩ := Option.bind_eq_some_iff.mp an
        obtain ⟨oldOut,ne,s,b,cap,write⟩ := (diagnosis_from_one_held_parse _ _ _ _ _ _ _ _).mp got
        exact ⟨oldOut,ne,x,fx,s,b,cap,write⟩
      · rintro ⟨prior,ne,x,fx,s,b,cap,write⟩
        have a : replayHeld (Successful := Successful)
            files x.packSites q x.parse x.roots x.recoveries (some (.diagnostic fs)) =
              some (.diagnostic out) :=
          (diagnosis_from_one_held_parse _ _ _ _ _ _ _ _).mpr ⟨prior,ne,s,b,cap,write⟩
        simpa [runSourceGate,h,fx] using a

/-- Any returned diagnostic has the held-original evidence even without
postulating the unproved equivalence to an independent grammar. -/
theorem source_gate_has_original_evidence
    (old : List OriginalPayload → OccurrenceQuery → Option (Reply Successful Fault))
    (fetch : List OriginalPayload → OccurrenceQuery → Option Acquired)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : List Fault)
    (h : runSourceGate old fetch files q = some (.diagnostic out)) :
    ∃ x, fetch files q = some x ∧ AcquiredWritten files q x := by
  let evidence : List OriginalPayload → OccurrenceQuery → Prop :=
    fun f q => ∃ x, fetch f q = some x ∧ AcquiredWritten f q x
  have contract : AcquisitionContract evidence fetch := fun _ _ => Iff.rfl
  exact ((source_gate_diagnostic_exact_under_acquisition _ _ _ contract _ _ _).mp h).2.2

#print axioms source_gate_resolved_exact
#print axioms source_gate_diagnostic_exact_under_acquisition
#print axioms source_gate_has_original_evidence

end Dots.I137.C668
