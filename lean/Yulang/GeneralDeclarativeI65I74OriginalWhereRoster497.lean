import Yulang.GeneralDeclarativeI65I74DecodeOriginalTail497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessOrigins350 (Table Attached attach)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 rosterCell485 OriginalRosterCell485
  roster_cell_reads_exactly_its_two_original_slots485 no_visible_slot_is_lost_in_the_exact_roster485)

/-- Root K2 is tested by the roster's enclosing entry. No prior support
is created or guessed by this helper. -/
def inspectOriginalTailCell497 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (t : Table) : Option OriginalWhereReport496 :=
  let s := p.old.state.core.current.ordinary
  decideOriginalWhereReport496 false (checkOriginalFieldLocator496 p a c)
    (checkBackedScalarConflict496 s t a.field.center)
    (checkOriginalWhereSpan496 p.old a) (checkBackedScalarInt496 s t a.field.center)
    (checkProjectedConstructor496 s t a.tail.lower) (originalWhereDigest496 p a c)

theorem original_cell_inspection_is_c496_off_raw_root497 (p : FullProblem)
    (a : RawWhereSpan494) (c : RawTailCandidateClaim493) (t : Table)
    (safe : ¬ RootCycle p.old.state p.old.root) :
    inspectOriginalTailCell497 p a c t = originalWhereReport496 p a c t := by
  have no : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
    Bool.eq_false_iff.mpr fun h => safe ((check_raw_K2_is_original_RootCycle496 p).mp h)
  simp [inspectOriginalTailCell497, original_where_early_gate_matches_decision496,no]

structure OriginalWhereCell497 where
  ordinal : Nat
  declaration : Declaration
  localResult : Option (RawTailCandidateClaim493 × Option OriginalWhereReport496)
  deriving DecidableEq

/-- none means no roster cell at i. A present cell with localResult=none
is outside this literal decoder, not a negative result. -/
def readOriginalWhereCell497 (p : FullProblem) (a : RawWhereSpan494)
    (t : Table) (i : Nat) : Option OriginalWhereCell497 := do
  let (o,d) ← rosterCell485 p i
  let result := (decodeTailCell497 p (a.names .lower) i o d).map fun c =>
    (c,inspectOriginalTailCell497 p a c t)
  pure ⟨o,d,result⟩

theorem original_where_cell_exact497 (p : FullProblem) (a : RawWhereSpan494)
    (t : Table) (i : Nat) (row : OriginalWhereCell497) :
    readOriginalWhereCell497 p a t i = some row ↔
      OriginalRosterCell485 p i (row.ordinal,row.declaration) ∧
        row.localResult =
          (decodeTailCell497 p (a.names .lower) i row.ordinal row.declaration).map
            (fun c => (c,inspectOriginalTailCell497 p a c t)) := by
  rw [← roster_cell_reads_exactly_its_two_original_slots485]
  cases read : rosterCell485 p i with
  | none => simp [readOriginalWhereCell497,read]
  | some cell =>
    rcases cell with ⟨o,d⟩
    rcases row with ⟨ord,decl,decoded⟩
    simp [readOriginalWhereCell497,read,OriginalWhereCell497.mk.injEq, and_assoc,eq_comm]
    intro a b
    subst ord
    subst decl
    rfl

theorem original_where_cell_exists_iff_visible497 (p : FullProblem) (a : RawWhereSpan494)
    (t : Table) (i : Nat) :
    (∃ row, readOriginalWhereCell497 p a t i = some row) ↔ i < (visible485 p).length := by
  constructor
  · rintro ⟨row,ran⟩
    have visible := (original_where_cell_exact497 ..).mp ran |>.1.1
    exact List.getElem?_eq_some_iff.mp visible |>.1
  · intro inRange
    obtain ⟨⟨o,d⟩,found⟩ := no_visible_slot_is_lost_in_the_exact_roster485 p ⟨i,inRange⟩
    simp [readOriginalWhereCell497,found]

def originalWhereRosterRows497 (p : FullProblem) (a : RawWhereSpan494) (t : Table) :
    List (Option OriginalWhereCell497) :=
  (List.range (visible485 p).length).map (readOriginalWhereCell497 p a t)

theorem original_where_roster_length497 (p : FullProblem) (a : RawWhereSpan494) (t : Table) :
    (originalWhereRosterRows497 p a t).length = (visible485 p).length := by
  simp [originalWhereRosterRows497]

theorem original_where_roster_preserves_exact_indices497 (p : FullProblem) (a : RawWhereSpan494)
    (t : Table) (i : Nat) (row : OriginalWhereCell497) :
    (originalWhereRosterRows497 p a t)[i]? = some (some row) ↔
      readOriginalWhereCell497 p a t i = some row := by
  constructor
  · intro h
    unfold originalWhereRosterRows497 at h
    obtain ⟨_,ran⟩ := (List.getElem?_eq_some_iff.mp h)
    simpa only [List.getElem_map,List.getElem_range] using ran
  · intro h
    have hlt := (original_where_cell_exists_iff_visible497 p a t i).mp ⟨row,h⟩
    have bound : i < (originalWhereRosterRows497 p a t).length := by
      rwa [original_where_roster_length497]
    rw [List.getElem?_eq_getElem bound]
    simp [originalWhereRosterRows497,h]

inductive OriginalWhereRoster497 where
  | rawRootCycle
  | malformedPhysicalTable
  | roster (rows : List (Option OriginalWhereCell497))
  deriving DecidableEq

def inspectOriginalWhereRoster497 (p : FullProblem) (a : RawWhereSpan494) (t : Table) :
    OriginalWhereRoster497 :=
  let s := p.old.state.core.current.ordinary
  if checkRawDemandCycle496 s p.old.root.demand then .rawRootCycle
  else if (attach s t).isSome then .roster (originalWhereRosterRows497 p a t)
  else .malformedPhysicalTable

theorem original_roster_raw_root_gate_exact497 (p : FullProblem) (a : RawWhereSpan494) (t : Table) :
    inspectOriginalWhereRoster497 p a t = .rawRootCycle ↔ RootCycle p.old.state p.old.root := by
  rw [← check_raw_K2_is_original_RootCycle496 p]
  simp only [inspectOriginalWhereRoster497]
  split <;> rename_i h
  · simp [h]
  · split <;> simp [h]

theorem original_roster_gate_is_exact497 (p : FullProblem) (a : RawWhereSpan494) (t : Table)
    (rows : List (Option OriginalWhereCell497)) :
    inspectOriginalWhereRoster497 p a t = .roster rows ↔
      ¬ RootCycle p.old.state p.old.root ∧
      Nonempty (Attached p.old.state.core.current.ordinary t) ∧ rows = originalWhereRosterRows497 p a t := by
  rw [← check_raw_K2_is_original_RootCycle496 p,← attachment_membership_guard_is_exact496]
  simp only [inspectOriginalWhereRoster497]
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i ht <;> simp [h,ht,eq_comm]

theorem original_roster_malformed_gate_exact497 (p : FullProblem) (a : RawWhereSpan494) (t : Table) :
    inspectOriginalWhereRoster497 p a t = .malformedPhysicalTable ↔
      ¬ RootCycle p.old.state p.old.root ∧ ¬ Nonempty (Attached p.old.state.core.current.ordinary t) := by
  rw [← check_raw_K2_is_original_RootCycle496 p,← attachment_membership_guard_is_exact496]
  simp only [inspectOriginalWhereRoster497]
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i ht <;> simp [h,ht]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
