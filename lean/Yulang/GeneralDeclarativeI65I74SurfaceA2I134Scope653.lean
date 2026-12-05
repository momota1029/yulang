import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Roster653
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Origins652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

def visibleBinder (h : HeadRead) : Prop :=
  h.head.visibility = .band ∨ h.head.visibility = .publicChild

theorem visible_row_iff (p : InputRead) (h : HeadRead) :
    h ∈ p.visible ↔ h ∈ p.loaded ∧ visibleBinder h := by
  unfold InputRead.visible visibleBinder
  rw [List.mem_filter]
  cases h.head.visibility <;> simp [Visibility.visible]

/-- Apply the new source-only scope test before using the legacy *shape
probe*. Deliberately not an original-source typecheck: legacy value wire
and tier decisions remain in their projected domain. -/
def scopedShape (files : List OriginalFile) (q : OriginalOccurrence) : Option SameShapeProbe := do
  let p ← guardedInput files q
  let s ← shapeProbe files q
  if s.input = p then some s else none

open I133 I133.I136 in
def scopedShapeOutcome (files : List OriginalFile) (q : OriginalOccurrence) :
    Option Pilot650 := do
  let s ← scopedShape files q
  runPilot651 s.files s.occurrence

theorem scoped_shape_source (files : List OriginalFile) (q : OriginalOccurrence)
    (s : SameShapeProbe) (allowed : scopedShape files q = some s) :
    SourceIngress files q s.input ∧ shapeProbe files q = some s := by
  unfold scopedShape at allowed
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at allowed
  obtain ⟨p,read,t,shape,eq⟩ := allowed
  split at eq
  · rename_i same
    cases Option.some.inj eq
    exact ⟨same.symm ▸ (source_ingress_exact _ _ _).mp read,shape⟩
  · contradiction

structure CheckedRows where
  input : InputRead
  receipts : List Receipt
  deriving DecidableEq, Repr

/-- Report the row receipt for each loaded row head, even a private one.
Visibility and later selection do not prune this source receipt list. -/
def runRows (files : List OriginalFile) (q : OriginalOccurrence) : Option CheckedRows := do
  let p ← guardedInput files q
  pure ⟨p,p.loaded.map (makeReceipt p.argument)⟩

def checkRows (files : List OriginalFile) (q : OriginalOccurrence) (x : CheckedRows) : Bool :=
  decide (runRows files q = some x)

def WrittenRows (files : List OriginalFile) (q : OriginalOccurrence) (x : CheckedRows) : Prop :=
  SourceIngress files q x.input ∧ x.receipts = x.input.loaded.map (makeReceipt x.input.argument)

theorem check_rows_exact (files : List OriginalFile) (q : OriginalOccurrence) (x : CheckedRows) :
    checkRows files q x = true ↔ WrittenRows files q x := by
  unfold checkRows WrittenRows runRows
  rw [decide_eq_true_eq]
  cases x with
  | mk p cs =>
    cases r : guardedInput files q with
    | none =>
      have outside : ¬ SourceIngress files q p := by
        intro source
        have h := (source_ingress_exact _ _ _).mpr source
        rw [r] at h
        contradiction
      simp [outside,bind,Option.bind]
    | some got =>
      change some ({input := got,receipts := got.loaded.map (makeReceipt got.argument)} :
        CheckedRows) = some ⟨p,cs⟩ ↔ _
      rw [Option.some.injEq,CheckedRows.mk.injEq]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨(source_ingress_exact _ _ _).mp r,h.symm⟩
      · rintro ⟨source,h⟩
        have eq := Option.some.inj (r.symm.trans ((source_ingress_exact _ _ _).mpr source))
        cases eq
        exact ⟨rfl,h.symm⟩

theorem every_checked_roster_model (files : List OriginalFile) (q : OriginalOccurrence)
    (x : CheckedRows) (checked : checkRows files q x = true) :
    SourceIngress files q x.input ∧
    ∀ v, SourceRosterRows x.input v ↔ v (.seed x.input.argument.callbackSite) = x.input.argument.body.seed ∧
      GlobalModel (rosterFlows x.input) v :=
  ⟨((check_rows_exact _ _ _).mp checked).1,roster_model_exact x.input⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
