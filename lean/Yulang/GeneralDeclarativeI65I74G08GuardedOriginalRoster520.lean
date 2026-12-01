import Yulang.GeneralDeclarativeI65I74G08ReadOuterRival520
import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519

set_option maxHeartbeats 23000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

inductive GuardedG08Assessment520 {p : FullProblem} (s : SourceLedger502 p)
    (rows : List Equation) (i ord : Nat) (d : Declaration) where
  | unchanged (old : ActualCandidateAssessment518 p rows ord d)
  | guarded (conflict : GuardedOuterRival520 s i ord d)

inductive GuardedG08Roster520 {p : FullProblem} (s : SourceLedger502 p) (rows : List Equation) :
    Nat → List Declaration → Type where
  | nil {i} : GuardedG08Roster520 s rows i []
  | cons {i ord d ds} (atSource : OriginalRosterCell485 p i (ord,d))
      (one : GuardedG08Assessment520 s rows i ord d) (rest : GuardedG08Roster520 s rows (i+1) ds) :
      GuardedG08Roster520 s rows i (d::ds)

abbrev GuardedG08Reader520 {p : FullProblem} (s : SourceLedger502 p) (rows : List Equation) :=
  (i ord : Nat) → (d : Declaration) → OriginalRosterCell485 p i (ord,d) →
    Option (GuardedG08Assessment520 s rows i ord d)

/-- A source may supply the original verdict or independently request
the scoped-clash format. Missing/misread proof is no assessment at all. -/
abbrev OriginalAssessmentInput520 (p : FullProblem) (rows : List Equation) :=
  (i ord : Nat) → (d : Declaration) → OriginalRosterCell485 p i (ord,d) →
    Option (Sum (ActualCandidateAssessment518 p rows ord d) GuardedOuterWire520)

def readGuardedAssessment520 {p : FullProblem} (s : SourceLedger502 p) {rows : List Equation}
    (packet : OriginalAssessmentInput520 p rows) : GuardedG08Reader520 s rows :=
  fun i ord d cell => do
    match ← packet i ord d cell with
    | .inl original => pure (.unchanged original)
    | .inr code => (readGuardedOuterRival520 s i ord d code).map .guarded

def readGuardedG08Roster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (rd : GuardedG08Reader520 s rows) :
    (i : Nat) → (ds : List Declaration) → Option (GuardedG08Roster520 s rows i ds)
  | _,[] => some .nil
  | i,d::ds => do
    let (ord,_) ← rosterCell485 p i
    if found : rosterCell485 p i = some (ord,d) then
      let cell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mp found
      let here ← rd i ord d cell
      let tail ← readGuardedG08Roster520 rd (i+1) ds
      pure (.cons cell here tail)
    else none

structure GuardedG08Summary520 (p : FullProblem) (rows : List Equation) where
  raw : List Nat
  waiting : Bool
  positives : List (SelectedG08Cell518 p rows)

def GuardedG08Roster520.summary {p s rows i ds} :
    @GuardedG08Roster520 p s rows i ds → GuardedG08Summary520 p rows
  | .nil => ⟨[],false,[]⟩
  | @GuardedG08Roster520.cons _ _ _ i ord d _ atCell assessment tail =>
    let later := tail.summary
    match assessment with
    | .unchanged (.matched c) => ⟨ord :: later.raw,later.waiting,⟨i,ord,d,atCell,c⟩ :: later.positives⟩
    | .unchanged (.waiting _) => ⟨ord :: later.raw,true,later.positives⟩
    | .unchanged (.incompatible _) | .guarded _ => ⟨ord :: later.raw,later.waiting,later.positives⟩

/-- Same gate ordering as C518/C519, applied to the roster whose extra
negative form was validated before this function is called. -/
def electGuardedSummary520 {p : FullProblem} {rows : List Equation}
    (summary : GuardedG08Summary520 p rows) (gate : Option PreElection485) :
    Option (SelectedG08Cell518 p rows) :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none else
  match gate with
  | some (.allSafe actual) =>
    if actual = summary.raw ∧ summary.waiting = false then
      match summary.positives with
      | [candidate] => some candidate
      | _ => none
    else none
  | _ => none

def electGuardedOpenRoster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : GuardedG08Roster520 s rows 0 (visible485 p)) {n : Nat} (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p rows) :=
  electGuardedSummary520 t.summary (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520
    {p : FullProblem} {rows : List Equation} (t : GuardedG08Summary520 p rows)
    (gate : Option PreElection485) (c : SelectedG08Cell518 p rows) :
    electGuardedSummary520 t gate = some c ↔
      ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
      gate = some (.allSafe t.raw) ∧ t.waiting = false ∧ t.positives = [c] := by
  rw [← check_raw_demand_cycle_exact496]
  cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand
  · cases gate with
    | none => simp [electGuardedSummary520,raw]
    | some g =>
      cases g with
      | recursive => simp [electGuardedSummary520,raw]
      | allSafe ords =>
        by_cases ordered : ords = t.raw <;> cases waits : t.waiting <;>
          simp [electGuardedSummary520,raw,ordered,waits]
        split
        · rename_i hit eq
          simp [eq]
        · rename_i no
          simp_all
  · simp [electGuardedSummary520,raw]

def includeOldG08Roster520 {p rows i ds} (s : SourceLedger502 p) :
    ActualG08Roster518 p rows i ds → GuardedG08Roster520 s rows i ds
  | .nil => .nil
  | .cons cell a tail => .cons cell (.unchanged a) (includeOldG08Roster520 s tail)

theorem the_guarded_extension_preserves_the_entire_old_roster_summary520
    {p rows i ds} (s : SourceLedger502 p) (t : ActualG08Roster518 p rows i ds) :
    (includeOldG08Roster520 s t).summary = ⟨t.rawOrdinals,t.hasWaiting,t.positiveCells⟩ := by
  induction t with
  | nil => rfl
  | cons cell a tail ih =>
    cases a <;> simp [includeOldG08Roster520,GuardedG08Roster520.summary,
      ActualG08Roster518.rawOrdinals,ActualG08Roster518.hasWaiting,ActualG08Roster518.positiveCells,ih]

theorem the_new_guarded_selector_changes_no_result_on_old_complete_rosters520
    {p rows} (s : SourceLedger502 p) (t : ActualG08Roster518 p rows 0 (visible485 p))
    (g : Option PreElection485) :
    electGuardedSummary520 (includeOldG08Roster520 s t).summary g = trySelectFromActualGate518 t g := by
  rw [the_guarded_extension_preserves_the_entire_old_roster_summary520]
  rfl

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
