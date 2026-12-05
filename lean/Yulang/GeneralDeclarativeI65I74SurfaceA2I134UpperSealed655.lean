import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperRelease655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

structure RetainedPriority655 where
  priority : Priority655
  producer : Option UpperProducer655
  wire : Option UpperConsumerWire655
  deriving DecidableEq, Repr

def retainUpperRelease655 (e : ReadEntry) (a : Priority655) : Option RetainedPriority655 :=
  match a with
  | .upper (.checked st x m) => do
    let p ← readUpperProducer655 e st.terminal x
    return ⟨a,some p,readUpperWire655 (.checked st x m)⟩
  | _ => some ⟨a,none,none⟩

def RetainedExtrasWritten655 (e : ReadEntry) (a : RetainedPriority655) : Prop :=
  match a.priority with
  | .upper (.checked st x m) =>
    (∃ p, a.producer = some p ∧ UpperProducerWritten655 e st.terminal x p) ∧
    (match a.wire with
    | none => m.tokens ≠ [] ∧
      ∃ n m' tag, m = .collision n m' tag
    | some w => UpperWireWritten655 (.checked st x m) w)
  | _ => a.producer = none ∧ a.wire = none

private theorem missing_upper_wire655 (st : UpperStatic655) (x : BoundRow655) (m : MemberChoice655) :
    readUpperWire655 (.checked st x m) = none ↔
      m.tokens ≠ [] ∧ ∃ n m' tag, m = .collision n m' tag := by
  cases m <;> simp [readUpperWire655,MemberChoice655.tokens]

private theorem upper_wire_option655 (st : UpperStatic655) (x : BoundRow655) (m : MemberChoice655)
    (w : Option UpperConsumerWire655) :
    readUpperWire655 (.checked st x m) = w ↔
      (match w with
       | none => m.tokens ≠ [] ∧ ∃ n m' tag, m = .collision n m' tag
       | some wire => UpperWireWritten655 (.checked st x m) wire) := by
  cases w
  · exact missing_upper_wire655 st x m
  · exact upper_wire_exact655 _ _

theorem retain_upper_extras_exact655 (e : ReadEntry) (p : RetainedPriority655) :
    retainUpperRelease655 e p.priority = some p ↔ RetainedExtrasWritten655 e p := by
  cases p with
  | mk priority producer wire =>
    cases priority with
    | role o => simp [retainUpperRelease655,RetainedExtrasWritten655,eq_comm]
    | upper r =>
      cases r with
      | staticRejected st => simp [retainUpperRelease655,RetainedExtrasWritten655,eq_comm]
      | checked st x m =>
        constructor
        · intro h
          obtain ⟨g,rg,eq⟩ := Option.bind_eq_some_iff.mp h
          cases Option.some.inj eq
          exact ⟨⟨g,rfl,(upper_producer_exact655 _ _ _ _).mp rg⟩,
            (upper_wire_option655 _ _ _ _).mp rfl⟩
        · rintro ⟨⟨g,h,rg⟩,rw⟩
          dsimp only at h
          have mWire := (upper_wire_option655 st x m wire).mpr rw
          simp [retainUpperRelease655,h,(upper_producer_exact655 _ _ _ _).mpr rg,mWire]

def runRetainedPriority655 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option RetainedPriority655 := do
  let a ← runPriority655 files q
  let f ← readFrontier655 files q
  retainUpperRelease655 f.entry a

def RetainedPriorityWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : RetainedPriority655) : Prop :=
  ∃ front, FrontierWritten655 files q front ∧
    (match p.priority with
    | .upper a => upperEnvelopeMarker front.parts.receiver = true ∧
      UpperAnswerWritten655 files front.entry q a
    | .role r => upperEnvelopeMarker front.parts.receiver = false ∧
      OriginalObservationWritten files q r) ∧ RetainedExtrasWritten655 front.entry p

theorem retained_priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : RetainedPriority655) :
    runRetainedPriority655 files q = some p ↔ RetainedPriorityWritten655 files q p := by
  constructor
  · intro h
    simp only [runRetainedPriority655,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨a,read,f,fr,fin⟩ := h
    have eq : a = p.priority := by
      unfold retainUpperRelease655 at fin
      split at fin
      · obtain ⟨g,_,ret⟩ := Option.bind_eq_some_iff.mp fin
        have same := congrArg RetainedPriority655.priority (Option.some.inj ret)
        simpa using same
      · exact congrArg RetainedPriority655.priority (Option.some.inj fin)
    rw [eq] at fin read
    obtain ⟨f',fresh,orig⟩ := (priority_exact655 _ _ _).mp read
    have certified := (frontier_exact655 _ _ _).mpr fresh
    cases Option.some.inj (certified.symm.trans fr)
    exact ⟨f,fresh,orig,(retain_upper_extras_exact655 _ _).mp fin⟩
  · rintro ⟨f,wf,accept,extra⟩
    have fr := (frontier_exact655 _ _ _).mpr wf
    have read := (priority_exact655 _ _ _).mpr ⟨f,wf,accept⟩
    simp [runRetainedPriority655,read,fr,(retain_upper_extras_exact655 _ _).mpr extra]

def checkRetainedPriority655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : RetainedPriority655) : Bool :=
  decide (runRetainedPriority655 files q = some p)

theorem checked_retained_priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : RetainedPriority655) :
    checkRetainedPriority655 files q p = true ↔ RetainedPriorityWritten655 files q p := by
  simp only [checkRetainedPriority655,decide_eq_true_eq,retained_priority_exact655]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
