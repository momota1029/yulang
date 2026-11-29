import Yulang.GeneralDeclarativeI65I74G08OriginalRoster518

set_option maxHeartbeats 20000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485 PreElection485 visible485)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

structure SelectedG08Cell518 (p : FullProblem) (rows : List Equation) where
  visible : Nat
  raw : Nat
  decl : Declaration
  actual : OriginalRosterCell485 p visible (raw,decl)
  evidence : PositiveOriginalCandidate518 p rows raw decl

def ActualG08Roster518.rawOrdinals {p rows i ds} : ActualG08Roster518 p rows i ds → List Nat
  | .nil => []
  | @ActualG08Roster518.cons _ _ _ ord _ _ _ _ rest => ord :: rest.rawOrdinals

def ActualG08Roster518.positiveCells {p rows i ds} :
    ActualG08Roster518 p rows i ds → List (SelectedG08Cell518 p rows)
  | .nil => []
  | @ActualG08Roster518.cons _ _ i ord d _ actual assessment rest =>
    match assessment with
    | .matched hit => ⟨i,ord,d,actual,hit⟩ :: rest.positiveCells
    | .waiting _ | .incompatible _ => rest.positiveCells

def ActualG08Roster518.hasWaiting {p rows i ds} : ActualG08Roster518 p rows i ds → Bool
  | .nil => false
  | .cons _ assessment rest =>
    match assessment with
    | .waiting _ => true
    | .matched _ | .incompatible _ => rest.hasWaiting

def trySelectFromActualGate518 {p : FullProblem} {rows : List Equation}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gate : Option PreElection485) :
    Option (SelectedG08Cell518 p rows) :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand then none else
  match gate with
  | some (.allSafe actual) =>
    if actual = t.rawOrdinals ∧ t.hasWaiting = false then
      match t.positiveCells with
      | [candidate] => some candidate
      | _ => none
    else none
  | _ => none

/-- This is an independent eligibility condition, not a replacement
language-level classification for failed, missing or ambiguous reads. -/
def ActualG08UniqueSelection518 {p : FullProblem} {rows : List Equation}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gate : Option PreElection485)
    (chosen : SelectedG08Cell518 p rows) : Prop :=
  ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
  gate = some (.allSafe t.rawOrdinals) ∧ t.hasWaiting = false ∧ t.positiveCells = [chosen]

theorem g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p))
    (g : Option PreElection485) (c : SelectedG08Cell518 p rows) :
    trySelectFromActualGate518 t g = some c ↔ ActualG08UniqueSelection518 t g c := by
  constructor
  · intro yes
    cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand
    · cases g with
      | none => simp [trySelectFromActualGate518,raw] at yes
      | some g =>
        cases g with
        | recursive => simp [trySelectFromActualGate518,raw] at yes
        | allSafe ords =>
          simp only [trySelectFromActualGate518,raw,Bool.false_eq_true,ite_false] at yes
          split at yes
          · rename_i good
            split at yes
            · rename_i candidate found
              cases Option.some.inj yes
              exact ⟨fun cycle => Bool.noConfusion (raw.symm.trans
                ((check_raw_demand_cycle_exact496 ..).mpr cycle)),
                congrArg (fun os => some (PreElection485.allSafe os)) good.1,good.2,found⟩
            · contradiction
          · contradiction
    · simp [trySelectFromActualGate518,raw] at yes
  · rintro ⟨clear,g,settled,one⟩
    have flag : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false :=
      Bool.eq_false_iff.mpr (fun yes => clear ((check_raw_demand_cycle_exact496 ..).mp yes))
    simp [trySelectFromActualGate518,flag,g,settled,one]

theorem genuine_required_cycle_absence_or_changed_ordinal_list_never_yields_a_new_selected_candidate518
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p))
    (required : List Nat) (g : Option PreElection485)
    (blocked : g = none ∨ g = some (.recursive required) ∨
      (∃ ords, g = some (.allSafe ords) ∧ ords ≠ t.rawOrdinals)) :
    trySelectFromActualGate518 t g = none := by
  rcases blocked with rfl | rfl | ⟨ords,rfl,bad⟩ <;>
    cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand <;>
    simp_all [trySelectFromActualGate518]

theorem any_unfinished_candidate_blocks_this_selection_even_alongside_a_real_whole_match518
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p))
    (g : Option PreElection485) (waiting : t.hasWaiting = true) :
    trySelectFromActualGate518 t g = none := by
  cases g with
  | none =>
    cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand <;>
      simp [trySelectFromActualGate518,raw]
  | some g =>
    cases g <;> cases raw : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand <;>
      simp [trySelectFromActualGate518,raw,waiting]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
