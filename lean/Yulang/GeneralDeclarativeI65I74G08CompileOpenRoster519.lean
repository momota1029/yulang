import Yulang.GeneralDeclarativeI65I74G08OpenFootprint519
import Yulang.GeneralDeclarativeI65I74IndependentScopedPriority487

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def compileOpenArguments519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (i : Nat) (permit : CandidateVisitKey485 n → Bool) :
    Nat → List (Fin n) → Option (List (CandidateVisitKey485 n) × List (CandidatePathWire485 n))
  | _, [] => some ([],[])
  | a, root::rest => do
    let origin ← readOriginalOpenStart519 p gd pos i a root
    let (keys,wires) ← compileScopedFootprint487 rel palette a origin.site permit
    let (pending,later) ← compileOpenArguments519 p gd pos rel palette i permit (a+1) rest
    pure (keys ++ pending,wires ++ later)

def compileOpenCandidate519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (roots : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) (i : Nat) :
    Option (ComputedOriginalCandidate486 n) := do
  let (ord,d) ← rosterCell485 p i
  if d.head.length = p.old.root.demand.arguments.length &&
      roots.length = p.old.root.demand.arguments.length then
    let (keys,wires) ← compileOpenArguments519 p gd pos rel palette i (permit ord) 0 roots
    pure ⟨ord,keys,⟨i,wires⟩⟩
  else none

def compileOpenRoster519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (roots : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    Option (List (ComputedOriginalCandidate486 n)) :=
  (List.range (visible485 p).length).mapM (compileOpenCandidate519 p gd pos rel palette roots permit)

def OriginalDemandIsPoint519 (p : FullProblem) : Prop :=
  ∀ a ∈ p.old.root.demand.arguments, a.lower = a.center ∧ a.center = a.upper

theorem open_argument_start_is_the_exact_old_reader_on_point_demands519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (i a : Nat) (j : Fin n) (points : OriginalDemandIsPoint519 p) :
    readOriginalOpenStart519 p gd pos i a j =
      (readOriginalArgumentStart486 p gd pos i a j).map forgetOldPointStart519 := by
  cases old : readOriginalArgumentStart486 p gd pos i a j with
  | some s => exact (a_successful_old_point_start_translates_to_the_same_actual_source_and_site519 s).1
  | none =>
    cases checked : readOriginalOpenStart519 p gd pos i a j with
    | none => rfl
    | some s =>
      have oldSeen := (original_point_and_open_start_replay_are_exact_in_both_directions519 s
        (points _ (List.mem_of_getElem? s.head.actualArgument))).1
      rw [old] at oldSeen
      cases oldSeen

theorem original_open_argument_compiler_reduces_to_the_exact_old_point_compiler519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (i : Nat) (permit : CandidateVisitKey485 n → Bool) (a : Nat) (roots : List (Fin n))
    (points : OriginalDemandIsPoint519 p) :
    compileOpenArguments519 p gd pos rel palette i permit a roots =
      compileScopedArguments487 p gd pos rel palette i permit a roots := by
  induction roots generalizing a with
  | nil => rfl
  | cons root rest ih =>
    rw [compileOpenArguments519,compileScopedArguments487,
      open_argument_start_is_the_exact_old_reader_on_point_demands519 p gd pos i a root points]
    cases start : readOriginalArgumentStart486 p gd pos i a root with
    | none => rfl
    | some fromOld =>
      simp only [Option.map_some,bind,Option.bind,the_open_site_is_definitionally_the_same_structural_site_on_an_old_point519]
      rw [ih]

theorem complete_open_roster_compiler_keeps_every_old_candidate_key_and_wire_on_point_demands519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (roots : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (points : OriginalDemandIsPoint519 p) :
    compileOpenRoster519 p gd pos rel palette roots permit =
      compileScopedRoster487 p gd pos rel palette roots permit := by
  unfold compileOpenRoster519 compileScopedRoster487
  congr 1
  funext i
  unfold compileOpenCandidate519 compileScopedCandidate487
  cases source : rosterCell485 p i with
  | none => rfl
  | some row =>
    obtain ⟨ord,d⟩ := row
    simp only [bind,Option.bind,original_open_argument_compiler_reduces_to_the_exact_old_point_compiler519
      p gd pos rel palette i (permit ord) 0 roots points]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
