import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalFlow654

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open C653 I133

structure OriginalObservation654 where
  result : OriginalResult654
  release : Option ReleaseTokens654
  deriving DecidableEq, Repr

/-- The extra optional field is structurally absent only for diagnostics.
In the typed branch its bytes are mandatory even when there is no kept
candidate or the bounded dictionary is not ready. It has no role in
selection, generated constraints, or comparing associated outputs. -/
def observeOriginal (files : List OriginalFile) (q : OriginalOccurrence) :
    Option OriginalObservation654 := do
  let r ← runOriginalResult files q
  match r.judgment with
  | .staticRejected _ => return ⟨r,none⟩
  | .elected p =>
    let tokens ← readReleaseTokens files p.prelude
    return ⟨r,some tokens⟩

def ObservationTokensWritten (files : List OriginalFile) (r : OriginalResult654) :
    Option ReleaseTokens654 → Prop :=
  match r.judgment with
  | .staticRejected _ => fun w => w = none
  | .elected p => fun w => ∃ z, w = some z ∧ ReleaseTokensWritten files p.prelude z

def OriginalObservationWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalObservation654) : Prop :=
  OriginalResultWritten files q r.result ∧ ObservationTokensWritten files r.result r.release

theorem observe_original_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalObservation654) :
    observeOriginal files q = some r ↔ OriginalObservationWritten files q r := by
  constructor
  · intro rd
    unfold observeOriginal at rd
    obtain ⟨a,known,out⟩ := Option.bind_eq_some_iff.mp rd
    have written := (original_result_exact _ _ _).mp known
    cases a with
    | mk judgment ready =>
      cases judgment with
      | staticRejected x =>
        cases Option.some.inj out
        exact ⟨written,rfl⟩
      | elected p =>
        obtain ⟨tokens,orig,eq⟩ := Option.bind_eq_some_iff.mp out
        cases Option.some.inj eq
        exact ⟨written,⟨tokens,rfl,(read_release_tokens_exact _ _ _).mp orig⟩⟩
  · cases r with
    | mk result release =>
      rintro ⟨written,tokens⟩
      have original := (original_result_exact _ _ _).mpr written
      cases result with
      | mk judgment ready =>
        cases judgment with
        | staticRejected x =>
          have e : release = none := tokens
          cases e
          simp [observeOriginal,original]
        | elected p =>
          obtain ⟨site,e,rd⟩ := tokens
          have releaseRead := (read_release_tokens_exact _ _ _).mpr rd
          cases e
          simp [observeOriginal,original,releaseRead]

theorem observation_erases_to_original (files : List OriginalFile) (q : OriginalOccurrence) :
    (observeOriginal files q).map (·.result) = runOriginalResult files q := by
  cases run : runOriginalResult files q with
  | none => simp [observeOriginal,run]
  | some r =>
    have written := (original_result_exact _ _ _).mp run
    cases r with
    | mk judgment ready =>
      cases judgment with
      | staticRejected x => simp [observeOriginal,run]
      | elected p =>
        have typed : TypedElectionWritten files q p := written.1
        obtain ⟨tokens,read,_⟩ := original_release_tokens_total typed.2.2.2.1
        simp [observeOriginal,run,read]

def checkObservation (files : List OriginalFile) (q : OriginalOccurrence)
    (observation : OriginalObservation654) : Bool :=
  decide (observeOriginal files q = some observation)

theorem checked_observation_exact (files : List OriginalFile) (q : OriginalOccurrence)
    (r : OriginalObservation654) :
    checkObservation files q r = true ↔ OriginalObservationWritten files q r := by
  simp only [checkObservation,decide_eq_true_eq,observe_original_exact]

/-- The row graph and its interpreted models can be read in one pair of
proofs independently of whether the bounded dictionary was produced.
The edge theorem identifies the written order constraints and both
physical source endpoints; the model theorem identifies all solutions. -/
theorem accepted_original_row_problem (files : List OriginalFile) (q : OriginalOccurrence)
    (p : ScopedTypedWhere654) (a : Option ReadyWhereDict654) (t : Option ReleaseTokens654)
    (auth : checkObservation files q ⟨⟨.elected p,a⟩,t⟩ = true) :
    let source := p.inputs.source
    (∀ u v, (u,v) ∈ rosterFlows source ↔
      AuthoredFlow source u v ∧
        (∃ x : String, WindowInOriginal files x.toUTF8 (RowKeySite u)) ∧
        (∃ y : String, WindowInOriginal files y.toUTF8 (RowKeySite v))) ∧
    (∀ rows, SourceRosterRows source rows ↔
      rows (.seed source.argument.callbackSite) = source.argument.body.seed ∧
      GlobalModel (rosterFlows source) rows) := by
  have written := (checked_observation_exact _ _ _).mp auth
  have typed : TypedElectionWritten files q p := written.1.1
  exact ⟨generated_row_edges_have_original_direction_and_bytes typed.2.2.1.1,
    roster_model_exact p.inputs.source⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
