import Geometry662

namespace I137Observer662

inductive CoverageResult where
  | outsideFragment
  | unavailable
  | noSingleOwner
  | wrongWindows
  | localRecovery
  | matched
  deriving DecidableEq, Repr

/-- Missing a scope witness, failure of the producer, and valid observed
absence are different outcomes. In particular no synthetic empty list
is substituted when structural recovery projection is unavailable. -/
def classifyObservation662 (prediction : Option (Span × Three))
    (bs : List Binding) (rs : Option (List Recovery)) : CoverageResult :=
  match prediction with
  | none => .outsideFragment
  | some (target,wanted) =>
    match rs with
    | none => .unavailable
    | some _ => match bs.filter (·.myByte == target.lo) with
      | [b] => match extract b with
        | none => .noSingleOwner
        | some found =>
          if found ≠ wanted then .wrongWindows
          else if recoverySafe rs target b.rootOrd then .matched
          else .localRecovery
      | _ => .noSingleOwner

theorem classify_is_outside_iff662 (p : Option (Span × Three))
    (bs : List Binding) (rs : Option (List Recovery)) :
    classifyObservation662 p bs rs = .outsideFragment ↔ p = none := by
  cases p with
  | none => simp [classifyObservation662]
  | some w =>
    obtain ⟨target,wanted⟩ := w
    cases rs with
    | none => simp [classifyObservation662]
    | some rr =>
      simp only [classifyObservation662]
      cases h : bs.filter (·.myByte == target.lo) with
      | nil => simp
      | cons b bs =>
        cases bs with
        | cons _ _ => simp
        | nil =>
          cases x : extract b with
          | none => simp [x]
          | some found =>
            by_cases e : found = wanted
            · subst found
              by_cases r : recoverySafe (some rr) target b.rootOrd = true <;> simp [x,r]
            · simp [x,e]

theorem classify_missing_projection662 (p : Option (Span × Three))
    (bs : List Binding) :
    classifyObservation662 p bs none = .unavailable ↔ p.isSome = true := by
  cases p with
  | none => simp [classifyObservation662]
  | some w => cases w; simp [classifyObservation662]

theorem classify_matches_iff662 (target : Span) (wanted : Three) (bs : List Binding)
    (rs : Option (List Recovery)) :
    classifyObservation662 (some (target,wanted)) bs rs = .matched ↔
      compare target bs rs wanted = true := by
  cases rs with
  | none =>
    simp only [classifyObservation662,compare]
    cases h : bs.filter (·.myByte == target.lo) with
    | nil => simp
    | cons b bs => cases bs <;> simp [recoverySafe]
  | some rr =>
    simp only [classifyObservation662,compare]
    cases h : bs.filter (·.myByte == target.lo) with
    | nil => simp
    | cons b bs =>
      cases bs with
      | cons _ _ => simp
      | nil =>
        cases x : extract b with
        | none => simp [x]
        | some found =>
          by_cases e : found = wanted
          · subst found
            by_cases r : recoverySafe (some rr) target b.rootOrd = true <;> simp [x,r]
          · simp [x,e]

end I137Observer662

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Observer662

def comparisonStatus662 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) : CoverageResult :=
  classifyObservation662 ((predict662 files q).map fun x => (span662 x.original,x.spans)) bs rs

/-- Actual predictions can be sent to an *observer*. However a projection
error is never a negative fact about whether the original file contains
the method call. -/
theorem comparison_status_success662 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    comparisonStatus662 files q bs rs = .matched ↔ comparePredicted662 files q bs rs = true := by
  cases pred : predict662 files q with
  | none => simp [comparisonStatus662,comparePredicted662,pred,classifyObservation662]
  | some p => simp [comparisonStatus662,comparePredicted662,pred,classify_matches_iff662]

theorem comparison_status_outside662 (files : List OriginalFile) (q : OriginalOccurrence)
    (bs : List I137Observer662.Binding) (rs : Option (List Recovery)) :
    comparisonStatus662 files q bs rs = .outsideFragment ↔
      ¬(OccurrenceWritten files q ∧ SealedInput files q) := by
  rw [← predict_iff_sealed_occurrence]
  cases pred : predict662 files q <;>
    simp [comparisonStatus662,pred,classify_is_outside_iff662]

#print axioms I137Observer662.classify_is_outside_iff662
#print axioms I137Observer662.classify_missing_projection662
#print axioms I137Observer662.classify_matches_iff662
#print axioms comparison_status_success662
#print axioms comparison_status_outside662

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
