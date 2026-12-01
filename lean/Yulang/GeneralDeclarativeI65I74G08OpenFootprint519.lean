import Yulang.GeneralDeclarativeI65I74G08OpenSignedPath519

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions graphOf)
open CandidateTape485
open QuotientObservation471 (ReturnsUpToEquality)

/-- The key plan is passed separately from the proposed signed wires.
Every entry must be a proper visit at its literal source path and position. -/
def readOpenFootprint519 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (i : Nat) (permit : Nat → CandidateVisitKey485 n → Bool) :
    List (CandidateVisitKey485 n) → List (CandidatePathWire485 n) → Option (List Bool)
  | [],[] => some []
  | key::keys,w::ws => do
    if key = candidateVisitKey485 w ∧ w.trail.tail ≠ [] then
      let checked ← readOriginalOpenPath519 p gd pos rel i w
      if originalSuffixPermitted487 (permit checked.origin.ordinal)
          (originalVisitAnchor487 w.headArgument checked.origin.site)
          (w.trail.tail.map Prod.fst) (w.trail.tail.map (fun pair => pair.2.which)) then
        let next ← readOpenFootprint519 p gd pos rel i permit keys ws
        pure (checked.sign::next)
      else none
    else none
  | _,_ => none

inductive ExactOpenFootprint519 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (i : Nat) (Allowed : Nat → CandidateVisitKey485 n → Prop) :
    List (CandidateVisitKey485 n) → List (CandidatePathWire485 n) → List Bool → Prop where
  | nil : ExactOpenFootprint519 p gd pos rel i Allowed [] [] []
  | cons {w keys ws bits} (checked : OriginalOpenPath519 p gd pos rel i w)
      (proper : w.trail.tail ≠ [])
      (auth : IndependentPrefixPermission487 (Allowed checked.origin.ordinal)
        (originalVisitAnchor487 w.headArgument checked.origin.site)
        (w.trail.tail.map Prod.fst) (w.trail.tail.map (fun pair => pair.2.which)))
      (tail : ExactOpenFootprint519 p gd pos rel i Allowed keys ws bits) :
      ExactOpenFootprint519 p gd pos rel i Allowed (candidateVisitKey485 w::keys) (w::ws) (checked.sign::bits)

theorem open_footprint_replay_checks_every_ordered_wire_with_independent_original_prefix_authority519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (i : Nat) (permit : Nat → CandidateVisitKey485 n → Bool)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    {keys wires bits} (run : readOpenFootprint519 p gd pos rel i permit keys wires = some bits) :
    ExactOpenFootprint519 p gd pos rel i Allowed keys wires bits := by
  induction keys generalizing wires bits with
  | nil =>
    cases wires with
    | nil => cases Option.some.inj run; exact .nil
    | cons => simp [readOpenFootprint519] at run
  | cons key keys ih =>
    cases wires with
    | nil => simp [readOpenFootprint519] at run
    | cons w ws =>
      simp only [readOpenFootprint519] at run
      split at run
      · rename_i exactWord
        obtain ⟨checked,_,prefRun⟩ := Option.bind_eq_some_iff.mp run
        split at prefRun
        · rename_i granted
          obtain ⟨more,next,output⟩ := Option.bind_eq_some_iff.mp prefRun
          cases Option.some.inj output
          have law := (finite_prefix_check_is_iff_the_independent_ordered_permissions487
            (lawful checked.origin.ordinal) ..).mp granted
          rcases exactWord with ⟨rfl,proper⟩
          exact .cons checked proper law (ih next)
        · contradiction
      · contradiction

theorem a_positive_open_footprint_bit_is_the_same_proper_original_terminal_return519
    {n p gd pos rel i Allowed keys ws bits}
    (exact : @ExactOpenFootprint519 n p gd pos rel i Allowed keys ws bits)
    (idx : Nat) (yes : bits[idx]? = some true) :
    ∃ w : CandidatePathWire485 n, ∃ checked : OriginalOpenPath519 p gd pos rel i w,
      ws[idx]? = some w ∧ keys[idx]? = some (candidateVisitKey485 w) ∧ w.trail.tail ≠ [] ∧
      (visible485 p)[i]? = some checked.origin.head.declaration ∧
      (declared485 p)[checked.origin.ordinal]? = some checked.origin.head.declaration ∧
      ReturnsUpToEquality (graphOf p.old.state.core pos) checked.finish.index := by
  induction exact generalizing idx with
  | nil => simp at yes
  | cons checked proper auth tail ih =>
    cases idx with
    | zero =>
      have source := a_read_open_signed_path_keeps_the_original_cell_and_checks_its_own_terminal_return519 checked
      exact ⟨_,checked,rfl,rfl,proper,source.1,source.2.1,source.2.2.mp (Option.some.inj yes)⟩
    | succ k => exact ih k yes

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
