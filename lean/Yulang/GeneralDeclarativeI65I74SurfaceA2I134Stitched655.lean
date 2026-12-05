import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayElection655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643 I133

inductive StitchedAnswer655 where
  | prior (r : AttestedPriority655)
  | delayed (r : MixedRoleResult655)
  deriving DecidableEq, Repr

/-- No delayed path is tried on an upper-envelope source. For an
ordinary source, preserve any existing attested result exactly before
trying the bounded generated-name extension. -/
def runStitched655 (files : List OriginalFile) (q : OriginalOccurrence) : Option StitchedAnswer655 := do
  let front ← readFrontier655 files q
  if upperEnvelopeMarker front.parts.receiver then
    (runAttestedPriority655 files q).map .prior
  else match runAttestedPriority655 files q with
  | some known => some (.prior known)
  | none => (runMixedRole655 files q).map .delayed

def OriginalOrdinaryFront655 (files : List OriginalFile) (q : OriginalOccurrence) : Prop :=
  ∃ front, FrontierWritten655 files q front ∧ upperEnvelopeMarker front.parts.receiver = false

def StitchedWritten655 (files : List OriginalFile) (q : OriginalOccurrence) :
    StitchedAnswer655 → Prop
  | .prior r => AttestedPriorityWritten655 files q r
  | .delayed r =>
    OriginalOrdinaryFront655 files q ∧
    (∀ old, ¬ AttestedPriorityWritten655 files q old) ∧ MixedRoleWritten655 files q r

theorem retained_frontier_exists655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : AttestedPriority655} (old : AttestedPriorityWritten655 files q r) :
    ∃ front, FrontierWritten655 files q front := by
  obtain ⟨f,actual,_,_⟩ := old.1
  exact ⟨f,actual⟩

theorem stitched_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : StitchedAnswer655) :
    runStitched655 files q = some r ↔ StitchedWritten655 files q r := by
  constructor
  · intro checked
    unfold runStitched655 at checked
    obtain ⟨front,fr,body⟩ := Option.bind_eq_some_iff.mp checked
    have written := (frontier_exact655 _ _ _).mp fr
    cases envelope : upperEnvelopeMarker front.parts.receiver with
    | true =>
      simp only [envelope,ite_true] at body
      obtain ⟨a,prior,eq⟩ := Option.map_eq_some_iff.mp body
      cases eq
      exact (attested_priority_exact655 _ _ _).mp prior
    | false =>
      simp only [envelope,Bool.false_eq_true,ite_false] at body
      cases old : runAttestedPriority655 files q with
      | some a =>
        rw [old] at body
        cases Option.some.inj body
        exact (attested_priority_exact655 _ _ _).mp old
      | none =>
        rw [old] at body
        obtain ⟨a,read,eq⟩ := Option.map_eq_some_iff.mp body
        cases eq
        refine ⟨⟨front,written,envelope⟩,?_,(mixed_role_exact655 _ _ _).mp read⟩
        intro o offered
        have prior := (attested_priority_exact655 _ _ _).mpr offered
        rw [old] at prior
        contradiction
  · cases r with
    | prior old =>
      intro written
      have oldResult := (attested_priority_exact655 _ _ _).mpr written
      obtain ⟨f,front⟩ := retained_frontier_exists655 written
      have rd := (frontier_exact655 _ _ _).mpr front
      simp [runStitched655,rd,oldResult]
    | delayed d =>
      rintro ⟨⟨f,front,mode⟩,noPrior,delayed⟩
      have rd := (frontier_exact655 _ _ _).mpr front
      have dl := (mixed_role_exact655 _ _ _).mpr delayed
      have none : runAttestedPriority655 files q = none := by
        cases old : runAttestedPriority655 files q with
        | none => rfl
        | some a => exact False.elim (noPrior a ((attested_priority_exact655 _ _ _).mp old))
      simp [runStitched655,rd,mode,none,dl]

def checkStitched655 (files : List OriginalFile) (q : OriginalOccurrence) (r : StitchedAnswer655) : Bool :=
  decide (runStitched655 files q = some r)

theorem checked_stitched_exact655 (files : List OriginalFile) (q : OriginalOccurrence)
    (r : StitchedAnswer655) :
    checkStitched655 files q r = true ↔ StitchedWritten655 files q r := by
  simp only [checkStitched655,decide_eq_true_eq,stitched_exact655]

theorem no_delayed_path_on_upper655 {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} (genuine : FrontierWritten655 files q f)
    (upper : upperEnvelopeMarker f.parts.receiver = true) (r : MixedRoleResult655) :
    runStitched655 files q ≠ some (.delayed r) := by
  intro checked
  have ⟨⟨a,aw,low⟩,_,_⟩ := (stitched_exact655 _ _ _).mp checked
  have first := (frontier_exact655 _ _ _).mpr genuine
  have second := (frontier_exact655 _ _ _).mpr aw
  cases Option.some.inj (second.symm.trans first)
  exact Bool.false_ne_true (low.symm.trans upper)

theorem prior_attestation_preserved655 {files : List OriginalFile} {q : OriginalOccurrence}
    {r : AttestedPriority655} (known : runAttestedPriority655 files q = some r) :
    runStitched655 files q = some (.prior r) :=
  (stitched_exact655 _ _ _).mpr ((attested_priority_exact655 _ _ _).mp known)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
