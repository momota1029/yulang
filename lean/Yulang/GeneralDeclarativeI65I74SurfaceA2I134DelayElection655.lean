import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayRoster655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

def MixedInput655.core (p : MixedInput655) : WhereInput654 :=
  ⟨p.source,p.receiver,p.rows.map (fun w => ⟨w.head,w.clauses,w.methods⟩)⟩

structure MixedElection655 where
  statics : OriginalStatic654
  inputs : MixedInput655
  prelude : PreludePacket
  decision : OriginalElection
  deriving DecidableEq, Repr

def readMixedElection655 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option MixedElection655 := do
  let st ← readOriginalStatic files q
  if st.faults.isEmpty then
    let input ← readMixedInput655 files q st
    let p ← runPrelude files q
    if WherePreludeAgrees p input.core then
      some ⟨st,input,p,whereElection input.receiver input.visible⟩
    else none
  else none

def MixedElectionWritten655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : MixedElection655) : Prop :=
  OriginalOrderedStaticWritten files q p.statics ∧ p.statics.faults = [] ∧
  MixedInputWritten655 files q p.statics p.inputs ∧ PreludeOriginWritten files q p.prelude ∧
  WherePreludeAgrees p.prelude p.inputs.core ∧
  WhereElectionWritten p.inputs.receiver p.inputs.visible p.decision

theorem mixed_election_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (p : MixedElection655) :
    readMixedElection655 files q = some p ↔ MixedElectionWritten655 files q p := by
  constructor
  · intro rd
    unfold readMixedElection655 at rd
    obtain ⟨st,rr,rest⟩ := Option.bind_eq_some_iff.mp rd
    split at rest
    · rename_i clean
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rest
      obtain ⟨input,ir,pr,pp,tail⟩ := rest
      split at tail
      · rename_i agree
        cases Option.some.inj tail
        exact ⟨(original_ordered_static_exact _ _ _).mp rr,List.isEmpty_iff.mp clean,
          (mixed_input_exact655 _ _ _ _).mp ir,(original_prelude_exact _ _ _).mp pp,agree,
          (where_election_exact _ _ _).mp rfl⟩
      · contradiction
    · contradiction
  · rintro ⟨stat,clean,ingress,pr,agree,out⟩
    have rd := (original_ordered_static_exact _ _ _).mpr stat
    have ri := (mixed_input_exact655 _ _ _ _).mpr ingress
    have rp := (original_prelude_exact _ _ _).mpr pr
    have rc := (where_election_exact _ _ _).mpr out
    cases p
    dsimp only at clean agree rd ri rp rc
    simp [readMixedElection655,rd,ri,rp,clean,agree,rc]

def selectedMixedCandidates655 (p : MixedInput655) (h : HeadRead) : List MixedCandidate655 :=
  p.rows.filter (fun w => w.head.head.visibility.visible && w.head == h)

structure SelectedDelay655 where
  selected : MixedCandidate655
  plan : DemandPair655
  evidence : DelayedEvidence655
  deriving DecidableEq, Repr

def readSelectedDelay655 (files : List OriginalFile) (p : MixedElection655) :
    Option SelectedDelay655 := do
  let .kept h := p.decision | none
  let candidate ← unique (selectedMixedCandidates655 p.inputs h)
  let plan ← candidate.plan
  return ⟨candidate,plan,replayDelayed655 files p.prelude plan⟩

def SelectedDelayWritten655 (files : List OriginalFile) (p : MixedElection655)
    (out : SelectedDelay655) : Prop :=
  ∃ h, p.decision = .kept h ∧ selectedMixedCandidates655 p.inputs h = [out.selected] ∧
    out.selected.plan = some out.plan ∧ DelayedEvidenceWritten655 files p.prelude out.plan out.evidence

theorem selected_delay_exact655 (files : List OriginalFile) (p : MixedElection655)
    (out : SelectedDelay655) :
    readSelectedDelay655 files p = some out ↔ SelectedDelayWritten655 files p out := by
  constructor
  · intro rd
    unfold readSelectedDelay655 at rd
    split at rd
    · rename_i h verdict
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at rd
      obtain ⟨a,list,b,plan,eq⟩ := rd
      cases Option.some.inj eq
      exact ⟨h,verdict,(unique_exact _ _).mp list,plan,(delayed_evidence_exact655 _ _ _ _).mp rfl⟩
    · contradiction
  · rintro ⟨h,verdict,list,plan,delay⟩
    have r := (unique_exact _ _).mpr list
    have d := (delayed_evidence_exact655 _ _ _ _).mpr delay
    cases out
    dsimp only at plan r d
    simp [readSelectedDelay655,verdict,r,plan,d]

def OptionalSelectedDelayWritten655 (files : List OriginalFile) (p : MixedElection655) :
    Option SelectedDelay655 → Prop
  | some r => SelectedDelayWritten655 files p r
  | none => ∀ r, ¬ SelectedDelayWritten655 files p r

theorem optional_selected_delay_exact655 (files : List OriginalFile) (p : MixedElection655)
    (o : Option SelectedDelay655) :
    readSelectedDelay655 files p = o ↔ OptionalSelectedDelayWritten655 files p o := by
  cases o with
  | some r => exact selected_delay_exact655 _ _ _
  | none =>
    constructor
    · intro none r origin
      have would := (selected_delay_exact655 _ _ _).mpr origin
      rw [none] at would
      contradiction
    · intro no
      cases read : readSelectedDelay655 files p with
      | none => rfl
      | some r => exact False.elim (no r ((selected_delay_exact655 _ _ _).mp read))

structure MixedRoleResult655 where
  source : MixedElection655
  delayed : Option SelectedDelay655
  deriving DecidableEq, Repr

def runMixedRole655 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option MixedRoleResult655 := do
  let e ← readMixedElection655 files q
  return ⟨e,readSelectedDelay655 files e⟩

def MixedRoleWritten655 (files : List OriginalFile) (q : OriginalOccurrence) (r : MixedRoleResult655) : Prop :=
  MixedElectionWritten655 files q r.source ∧ OptionalSelectedDelayWritten655 files r.source r.delayed

theorem mixed_role_exact655 (files : List OriginalFile) (q : OriginalOccurrence) (r : MixedRoleResult655) :
    runMixedRole655 files q = some r ↔ MixedRoleWritten655 files q r := by
  constructor
  · intro rd
    obtain ⟨s,origin,eq⟩ := Option.bind_eq_some_iff.mp rd
    cases Option.some.inj eq
    exact ⟨(mixed_election_exact655 _ _ _).mp origin,(optional_selected_delay_exact655 _ _ _).mp rfl⟩
  · rintro ⟨source,delay⟩
    have rs := (mixed_election_exact655 _ _ _).mpr source
    have rd := (optional_selected_delay_exact655 _ _ _).mpr delay
    cases r
    simp [runMixedRole655,rs,rd]

theorem no_expansion_without_kept_head655 (files : List OriginalFile) (p : MixedElection655)
    (nonkeeper : ∀ h, p.decision ≠ .kept h) :
    readSelectedDelay655 files p = none := by
  apply (optional_selected_delay_exact655 _ _ _).mpr
  rintro r ⟨h,keep,_,_,_⟩
  exact nonkeeper h keep

/-- Once both original inputs share the same source-side election
skeleton, changing readiness or an associated output can only change
the selected payload, not static/role ordering or the K2 verdict. -/
theorem mixed_election_ignores_named_readiness655 {files other : List OriginalFile}
    {q r : OriginalOccurrence} {a b : MixedElection655}
    (aw : MixedElectionWritten655 files q a) (bw : MixedElectionWritten655 other r b)
    (rv : a.inputs.receiver = b.inputs.receiver)
    (same : a.inputs.visible.map electionInputs654 = b.inputs.visible.map electionInputs654) :
    a.decision = b.decision := by
  rw [← (where_election_exact _ _ _).mpr aw.2.2.2.2.2,
    ← (where_election_exact _ _ _).mpr bw.2.2.2.2.2]
  exact where_named_outputs_do_not_change_election _ _ _ _ rv same

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
