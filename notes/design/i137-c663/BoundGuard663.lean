import GuardedDiagnostic663
import BoundObserver662

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661

open I137Observer662

/-- An input-only diagnostic candidate. The independently chosen reader
is invoked on the original file only after local prefix/terminal guards.
No observation or proposed winning method is provided by the caller. -/
def runBoundGuard663 (observe : ObserverProducer662) (files : List OriginalFile)
    (q : OriginalOccurrence) : Option (List MethodFault) := do
  let .staticRejected ds ← runGuarded663 files q | none
  let e ← guardedPrediction663 files q
  let f ← targetOriginal662 files q
  let o ← observe f
  if compare (span662 e.original) o.bindings o.recoveries e.spans then some ds else none

def OriginalGuardedObserved663 (observe : ObserverProducer662) (files : List OriginalFile)
    (q : OriginalOccurrence) (ds : List MethodFault) : Prop :=
  DiagnosticGuardedWritten663 files q ds ∧
  ∃ e f o,
    guardedPrediction663 files q = some e ∧
    files.filter (fun x => x.path == q.path) = [f] ∧ observe f = some o ∧
    SameOwner (span662 e.original) o.bindings o.recoveries e.spans

theorem guarded_observation_exact663 (observe : ObserverProducer662) (files : List OriginalFile)
    (q : OriginalOccurrence) (ds : List MethodFault) :
    runBoundGuard663 observe files q = some ds ↔ OriginalGuardedObserved663 observe files q ds := by
  have diagnostic : runGuarded663 files q = some (.staticRejected ds) ↔
      DiagnosticGuardedWritten663 files q ds := by
    simpa only [checkGuarded663,decide_eq_true_eq] using diagnostic_guarded_exact663 files q ds
  constructor
  · intro success
    unfold runBoundGuard663 at success
    obtain ⟨out,got,step⟩ := Option.bind_eq_some_iff.mp success
    cases out with
    | resolved a => contradiction
    | staticRejected d =>
      obtain ⟨e,pr,step⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨f,target,step⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨o,projected,step⟩ := Option.bind_eq_some_iff.mp step
      by_cases h : compare (span662 e.original) o.bindings o.recoveries e.spans = true
      · have eq : d = ds := by simpa [h] using step
        subst d
        exact ⟨diagnostic.mp got, e,f,o,pr,(target_original_iff662 _ _ _).mp target,
          projected,(compare_exact _ _ _ _).mp h⟩
      · simp [h] at step
  · rintro ⟨diag,e,f,o,pr,target,projected,owns⟩
    simp [runBoundGuard663,diagnostic.mpr diag,pr,(target_original_iff662 _ _ _).mpr target,
      projected,(compare_exact _ _ _ _).mpr owns]

/-- Forward-compatible with the C662 proof about full byte acquisition:
the new prefix never permits a weaker original/projection pair. -/
theorem refined_guard_implies_old_bound663 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (h : runBoundGuard663 observe files q = some ds) : boundAudit662 observe files q ds = true := by
  obtain ⟨diag,e,f,o,pr,target,projected,owns⟩ := (guarded_observation_exact663 _ _ _ _).mp h
  have old := ((same_written_prefix663 _ _ _).mp diag).1
  have predicted := ((guarded_prediction_exact663 _ _ _).mp pr).2
  exact (bound_audit_exact662 _ _ _ _).mpr
    ⟨f,o,e,target,projected,old,predicted,predict_has_original_windows predicted,owns⟩

/-- Running with a projection that never returns recoveries can never
produce a diagnostic from this entry, even when a clean-looking owner
matches the wanted children. No missing projection is treated as empty. -/
theorem unavailable_cannot_produce663 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence)
    (noneSeen : ∀ f o, targetOriginal662 files q = some f → observe f = some o →
       o.recoveries = none) : runBoundGuard663 observe files q = none := by
  cases got : runBoundGuard663 observe files q with
  | none => rfl
  | some ds =>
    obtain ⟨_,e,f,o,_,found,proj,owner⟩ := (guarded_observation_exact663 _ _ _ _).mp got
    obtain ⟨b,_,_,rr,h,_⟩ := owner
    rw [noneSeen f o ((target_original_iff662 _ _ _).mpr found) proj] at h
    contradiction

/-- The exact original request's bytes (including all intervening
prefix bytes and the final LF) were supplied to this chosen reader.
This is a source-flow theorem, not a parser authentication axiom. -/
theorem refined_observer_gets_original663 (observe : ObserverProducer662)
    (files : List OriginalFile) (q : OriginalOccurrence) (ds : List MethodFault)
    (done : runBoundGuard663 observe files q = some ds) :
    ∃ f o e pre line,
      targetOriginal662 files q = some f ∧ observe f = some o ∧
      predict662 files q = some e ∧ f.bytes = (pre ++ line ++ "\n").toUTF8 ∧
      e.original.path = q.path ∧ e.original.row = q.row ∧
      SameOwner (span662 e.original) o.bindings o.recoveries e.spans :=
  acquired_bytes_are_exact_original662 _ _ _ _ (refined_guard_implies_old_bound663 _ _ _ _ done)

#print axioms guarded_observation_exact663
#print axioms refined_guard_implies_old_bound663
#print axioms unavailable_cannot_produce663
#print axioms refined_observer_gets_original663

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I133.I137661
