import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperTokens655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

theorem retained_producer_origin655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : RetainedPriority655} (written : RetainedPriorityWritten655 files q r)
    {a : UpperProducer655} (isProducer : r.producer = some a) :
    UpperOrigin655 files q a := by
  obtain ⟨f,incoming,_,ext⟩ := written
  have entry := incoming.1
  cases rp : r.priority with
  | role o =>
    rw [RetainedExtrasWritten655,rp] at ext
    have absent := ext.1
    rw [isProducer] at absent
    contradiction
  | upper u =>
    cases u with
    | staticRejected st =>
      rw [RetainedExtrasWritten655,rp] at ext
      have absent := ext.1
      rw [isProducer] at absent
      contradiction
    | checked st x m =>
      rw [RetainedExtrasWritten655,rp] at ext
      obtain ⟨p,ep,wp⟩ := ext.1
      cases Option.some.inj (ep.symm.trans isProducer)
      exact ⟨f.entry,st.terminal,x,entry,wp⟩

structure AttestedPriority655 where
  retained : RetainedPriority655
  releaseTokens : Option ReleaseTokens654
  deriving DecidableEq, Repr

def attachProducerTokens655 (files : List OriginalFile) (r : RetainedPriority655) :
    Option AttestedPriority655 :=
  match r.producer with
  | none => some ⟨r,none⟩
  | some p => (readUpperReleaseTokens655 files p).map fun t => ⟨r,some t⟩

def AttachmentWritten655 (files : List OriginalFile) (r : AttestedPriority655) : Prop :=
  match r.retained.producer with
  | none => r.releaseTokens = none
  | some p => ∃ t, r.releaseTokens = some t ∧ UpperReleaseTokensWritten655 files p t

theorem attach_producer_tokens_exact655 (files : List OriginalFile) (r : AttestedPriority655) :
    attachProducerTokens655 files r.retained = some r ↔ AttachmentWritten655 files r := by
  cases r with
  | mk retained releaseTokens =>
    cases produced : retained.producer with
    | none => simp [attachProducerTokens655,AttachmentWritten655,produced,eq_comm]
    | some p =>
      simp only [attachProducerTokens655,AttachmentWritten655,produced,Option.map_eq_some_iff,
        upper_release_tokens_exact655,AttestedPriority655.mk.injEq,true_and]
      constructor
      · rintro ⟨t,w,e⟩
        exact ⟨t,e.symm,w⟩
      · rintro ⟨t,e,w⟩
        exact ⟨t,w,e.symm⟩

def runAttestedPriority655 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option AttestedPriority655 :=
  (runRetainedPriority655 files q).bind (attachProducerTokens655 files)

def AttestedPriorityWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : AttestedPriority655) : Prop :=
  RetainedPriorityWritten655 files q r.retained ∧ AttachmentWritten655 files r

theorem attested_priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : AttestedPriority655) :
    runAttestedPriority655 files q = some r ↔ AttestedPriorityWritten655 files q r := by
  constructor
  · intro check
    obtain ⟨base,rd,put⟩ := Option.bind_eq_some_iff.mp check
    have same : base = r.retained := by
      unfold attachProducerTokens655 at put
      split at put
      · exact congrArg AttestedPriority655.retained (Option.some.inj put)
      · obtain ⟨t,_,eq⟩ := Option.map_eq_some_iff.mp put
        exact congrArg AttestedPriority655.retained eq
    rw [same] at put rd
    exact ⟨(retained_priority_exact655 _ _ _).mp rd,(attach_producer_tokens_exact655 _ _).mp put⟩
  · rintro ⟨retained,tokens⟩
    exact Option.bind_eq_some_iff.mpr ⟨r.retained,(retained_priority_exact655 _ _ _).mpr retained,
      (attach_producer_tokens_exact655 _ _).mpr tokens⟩

theorem upper_tokens_do_not_change_priority655 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runAttestedPriority655 files q).map (·.retained) = runRetainedPriority655 files q := by
  cases cut : runRetainedPriority655 files q with
  | none => simp [runAttestedPriority655,cut]
  | some r =>
    have wr := (retained_priority_exact655 _ _ _).mp cut
    cases produced : r.producer with
    | none => simp [runAttestedPriority655,cut,attachProducerTokens655,produced]
    | some p =>
      obtain ⟨t,read,_⟩ := upper_release_tokens_total655 (retained_producer_origin655 wr produced)
      simp [runAttestedPriority655,cut,attachProducerTokens655,produced,read]

def checkAttestedPriority655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : AttestedPriority655) : Bool :=
  decide (runAttestedPriority655 files q = some r)

theorem checked_attested_priority_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : AttestedPriority655) :
    checkAttestedPriority655 files q r = true ↔ AttestedPriorityWritten655 files q r := by
  simp only [checkAttestedPriority655,decide_eq_true_eq,attested_priority_exact655]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
