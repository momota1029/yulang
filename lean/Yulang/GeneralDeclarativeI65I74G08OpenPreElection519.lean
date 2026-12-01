import Yulang.GeneralDeclarativeI65I74G08OpenPlanCoverage519
import Yulang.GeneralDeclarativeI65I74G08ApprovedNominalSlot518

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open GeneralDeclarativeHead320 (Equation)
open CandidateTape485
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck requestRootCheckSound AllRootSafe)

def readOpenSignedLocal519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    CandidateCheck (PlannedCandidateWire485 n) := fun ord d packet => do
  let (physical,decl) ← rosterCell485 p packet.visibleOrdinal
  if physical = ord ∧ decl = d then
    let generated ← compileOpenCandidate519 p gd pos rel palette coords permit packet.visibleOrdinal
    let bits ← readOpenFootprint519 p gd pos rel packet.visibleOrdinal permit generated.keys packet.paths
    pure (bits.any id)
  else none

def ExactOpenLocal519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) :
    CandidateLocal (PlannedCandidateWire485 n) := fun ord d packet bit =>
  OriginalRosterCell485 p packet.visibleOrdinal (ord,d) ∧
    ∃ (generated : ComputedOriginalCandidate486 n) (bits : List Bool),
      compileOpenCandidate519 p gd pos rel palette coords permit packet.visibleOrdinal = some generated ∧
      ExactOpenFootprint519 p gd pos rel packet.visibleOrdinal Allowed generated.keys packet.paths bits ∧
      bits.any id = bit

theorem reading_a_signed_open_cell_proves_its_literal_roster_slot_and_independent_prefixes519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    {ord d wire bit} (ran : readOpenSignedLocal519 p gd pos rel palette coords permit ord d wire = some bit) :
    ExactOpenLocal519 p gd pos rel palette coords permit Allowed ord d wire bit := by
  unfold readOpenSignedLocal519 at ran
  cases seat : rosterCell485 p wire.visibleOrdinal with
  | none => simp [seat] at ran
  | some pair =>
    obtain ⟨raw,row⟩ := pair
    simp only [seat,bind,Option.bind] at ran
    split at ran
    · rename_i literal
      rcases literal with ⟨rfl,rfl⟩
      cases plan : compileOpenCandidate519 p gd pos rel palette coords permit wire.visibleOrdinal with
      | none => simp [plan] at ran
      | some generated =>
        cases replay : readOpenFootprint519 p gd pos rel wire.visibleOrdinal permit generated.keys wire.paths with
        | none => simp [plan,replay] at ran
        | some bits =>
          have sign : bits.any id = bit := Option.some.inj (by simpa [plan,replay] using ran)
          exact ⟨(roster_cell_reads_exactly_its_two_original_slots485 ..).mp seat,generated,bits,plan,
            open_footprint_replay_checks_every_ordered_wire_with_independent_original_prefix_authority519
              p gd pos rel _ permit Allowed lawful replay,sign⟩
    · cases ran

/-- Dedicated nonempty-demand entry. It uses the existing root guard
and signed priority table, never retries an old rejection automatically. -/
def readOpenSignedRoster519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (List (Nat × Bool)) :=
  if !coords.isEmpty && decide (receipt.roots.map Checkpoint.which = coords) &&
    requestRootCheck p pos rel receipt.roots then
      readTape485 p (readOpenSignedLocal519 p gd pos rel
        (computedOriginalPalette486 p.old.state.core pos rel) coords permit) receipt.authoredTape
  else none

def gateOpenRoster519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option PreElection485 :=
  (readOpenSignedRoster519 p gd pos rel coords permit receipt).map gate485

def selectWithOpenSignedRoster519 {p : FullProblem} {rows : List Equation} {n : Nat}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p rows) :=
  trySelectFromActualGate518 t (gateOpenRoster519 p gd pos rel coords permit receipt)

theorem open_pre_election_uses_the_unchanged_raw_signed_priority_and_does_not_accept_a_true_visit519
    {p : FullProblem} {rows : List Equation} {n : Nat}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    {bits : List (Nat × Bool)} (has : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits)
    (ordinal : Nat) (returned : (ordinal,true) ∈ bits) :
    selectWithOpenSignedRoster519 t gd pos rel coords permit receipt = none := by
  have priority := (every_real_positive_is_kept_before_any_election485 bits ordinal returned).1
  exact genuine_required_cycle_absence_or_changed_ordinal_list_never_yields_a_new_selected_candidate518
    t (positiveOrdinals485 bits) _ (.inr (.inl (by simp [gateOpenRoster519,has,priority])))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
