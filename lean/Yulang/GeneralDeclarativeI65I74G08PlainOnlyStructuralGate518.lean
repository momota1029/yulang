import Yulang.GeneralDeclarativeI65I74G08UniqueFromOriginalGate518

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open GeneralDeclarativeHead320 (Equation)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarationPatterns (normalize Pattern)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeInspect321 (PatternK2)
open RetainedFull445 (FullProblem)
open CandidateTape485 (visible485 PreElection485)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

def PlainActualVisitFacts518 {s : I72.State} {q : I72.Request}
    (f : GeneralDeclarativeI65.AuthoredBodyFrame393 s.core q) (index : Nat) : Prop :=
  ∃ (written : Pattern) (actual : Capture) (code : Expr),
    f.decl.head[index]? = some written ∧ q.demand.arguments[index]? = some actual ∧
    translate (GeneralDeclarativeWitnessDeclaredState357.authoredRegistry s.core.current).constructors
      (GeneralSourceMetadataRows291.interpretation s.core.current.environment.source.snapshot) (normalize written) =
        some code ∧
    ¬ PatternK2 s.core.current.ordinary actual.lower code

theorem each_certified_plain_input_uses_the_old_structural_K2_judgment_at_its_exact_argument518
    {s q f rows r w} (a : PlainLocalAtFrame518 (s:=s) (q:=q) f rows r w) :
    PlainActualVisitFacts518 f r.argument := by
  have pat := a.read.actualGroup
  change a.read.declared.head[r.argument]? = some (authoredPlainTagTree517 r.tag a.read.tree) at pat
  rw [a.declared] at pat
  refine ⟨_,a.read.place.arg,_,pat,a.read.place.atArgument,
    translated_normalized_g08_head_is_the_original_tag_and_no_new_constructor517 _ _ r.tag a.read.tree,?_⟩
  intro recurs
  apply a.read.safe
  exact ⟨a.read.place.arg,List.mem_of_getElem? a.read.place.atArgument,
    (the_original_plain_merged_pattern_K2_is_exactly_at_the_tag_not_any_arm517 ..).mp recurs⟩

theorem attached_plain_tape_covers_the_unchanged_required_K2_question_of_every_real_argument518
    {s q f rows packets i} (t : OriginalPlainArgumentTape518 (s:=s) (q:=q) f rows i packets)
    (j : Nat) (hit : j < packets.length) : PlainActualVisitFacts518 f (i+j) := by
  induction t generalizing j with
  | nil => simp at hit
  | @cons start r w rest exact a tail ih =>
    cases j with
    | zero => simpa only [Nat.add_zero,← exact] using
        each_certified_plain_input_uses_the_old_structural_K2_judgment_at_its_exact_argument518 a
    | succ j =>
      rw [show start+j.succ = start+1+j by omega]
      exact ih j (by simpa using hit)

theorem whole_plain_head_checks_all_original_argument_visits_without_opening_any_arm518
    {s q f rows packets} (h : PlainWholeHead518 (s:=s) (q:=q) f rows packets) :
    ∀ j : Fin q.demand.arguments.length, PlainActualVisitFacts518 f j.val := by
  intro j
  have bound : j.val < packets.length := by rw [h.argumentCount]; exact j.isLt
  simpa only [Nat.zero_add] using attached_plain_tape_covers_the_unchanged_required_K2_question_of_every_real_argument518
    h.supplied j.val bound

inductive AllCellsAreActualPlain518 {p : FullProblem} {rows : List Equation} :
    {i : Nat} → {d : List GeneralDeclarations.Declaration} → ActualG08Roster518 p rows i d → Prop where
  | nil : AllCellsAreActualPlain518 .nil
  | cons {i ord d ds} {scope : CandidateTape485.OriginalRosterCell485 p i (ord,d)}
      {a : PlainCandidateAtOriginalSlot518 p rows ord d} {tail : ActualG08Roster518 p rows (i+1) ds}
      (ready : ∀ j : Fin p.old.root.demand.arguments.length, PlainActualVisitFacts518 a.frame j.val)
      (rest : AllCellsAreActualPlain518 tail) :
      AllCellsAreActualPlain518 (.cons scope (.matched (.wholePlain a)) tail)

def allCellsActualPlain518 {p rows i d} : ActualG08Roster518 p rows i d → Bool
  | .nil => true
  | .cons _ (.matched (.wholePlain _)) tail => allCellsActualPlain518 tail
  | .cons _ _ _ => false

theorem the_plain_only_gate_does_not_discard_any_nonplain_candidate_cell518
    {p rows i d} (t : ActualG08Roster518 p rows i d) :
    allCellsActualPlain518 t = true ↔ AllCellsAreActualPlain518 t := by
  constructor
  · induction t with
    | nil => exact fun _ => .nil
    | cons cell e tail ih =>
      cases e with
      | matched positive =>
        cases positive with
        | legacy _ => simp [allCellsActualPlain518]
        | wholePlain a =>
          intro pass
          exact .cons (whole_plain_head_checks_all_original_argument_visits_without_opening_any_arm518 a.completeHead)
            (ih pass)
      | incompatible _ => simp [allCellsActualPlain518]
      | waiting _ => simp [allCellsActualPlain518]
  · intro all
    induction all with
    | nil => rfl
    | cons _ _ ih => exact ih

/-- A separate all-plain structural proof, not a fallback from a rejected
signed legacy receipt. A partial/mixed/nonplain roster must use its own
independently authorized structural path. -/
def readOnlyPlainStructuralGate518 {p : FullProblem} {rows : List Equation}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) : Option PreElection485 :=
  if checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false ∧
    allCellsActualPlain518 t = true then some (.allSafe t.rawOrdinals) else none

theorem only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518
    {p : FullProblem} {rows : List Equation} (t : ActualG08Roster518 p rows 0 (visible485 p)) :
    readOnlyPlainStructuralGate518 t = some (.allSafe t.rawOrdinals) ↔
      ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand ∧
        AllCellsAreActualPlain518 t := by
  have clear : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false ↔
      ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand := by
    rw [← check_raw_demand_cycle_exact496]
    cases checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand <;> decide
  unfold readOnlyPlainStructuralGate518
  by_cases e : checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand = false ∧
      allCellsActualPlain518 t = true
  · rw [ite_eq_left e]
    exact ⟨fun _ => ⟨clear.mp e.1,
      (the_plain_only_gate_does_not_discard_any_nonplain_candidate_cell518 t).mp e.2⟩,fun _ => rfl⟩
  · rw [ite_eq_right e]
    exact ⟨fun h => by contradiction,fun h => False.elim (e ⟨clear.mpr h.1,
      (the_plain_only_gate_does_not_discard_any_nonplain_candidate_cell518 t).mpr h.2⟩)⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
