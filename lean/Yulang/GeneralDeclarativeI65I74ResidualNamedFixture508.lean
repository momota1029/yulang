import Yulang.GeneralDeclarativeI65I74ResidualWhereReceipt508
import Yulang.GeneralDeclarativeI65I74ResidualNamedReceipt508
import Yulang.GeneralDeclarativeI65I74ResidualFixture508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508
open GeneralDeclarativeI65 (AuthoredBodyFrame393 B6OccurrenceAtlas401 frameWhereKids400)
open GeneralDeclarations (Declaration Clause)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation Read)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeOrigins321 (Supported backed_iff)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open SourceSupport502.NativeCenter503 (fixedModes503)
open Checker408 (Problem)
open GeneralDeclarativeRecordResidual323 (withTail)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)

def clause508 : Clause := ⟨44,8,[.var 9],[]⟩

def declWithActualWhere508 : Declaration := {decl508 with requirements := [clause508]}

def namedBundle508 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,1,[]⟩,⟨8,1,[]⟩]⟩,[declWithActualWhere508]⟩

def splitAtName508 (n : Nat) : Equation :=
  ⟨0,withTail [(20,int508),(40,int508)] (.variable n)⟩

def residualAtName508 (n : Nat) : Equation :=
  ⟨n,withTail [(30,str508),(50,int508)] (endCode508 .exact)⟩

def exactNamedRows508 : List Equation :=
  [frontRow508,backRow508 .exact,splitAtName508 21,residualAtName508 21,
    splitAtName508 22,residualAtName508 22]

def buildNamed508 : Option Problem := do
  let c ← compile fixedModes503
  let b ← GeneralSourceMetadataBareBundle291.compile namedBundle508
  let env : Environment := ⟨0,0,0,fixedModes503,c,b⟩
  let st : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,exactNamedRows508⟩,[]⟩,List.replicate 10 [],[],[]⟩
  let atlas : B6OccurrenceAtlas401 st := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨st,atlas⟩,⟨[61,3],⟨7,[⟨0,0,0⟩],[]⟩⟩⟩

def namedExample508 : FullProblem := liftProblem (buildNamed508.get (by decide +kernel))

def namedBacking508 :
    Supported namedExample508.old.state.core.current.ordinary (fun _ => False) where
  derivesFrom e
    | .source => e ∈ exactNamedRows508
    | .output _ => False
  ordinary := by
    intro e origin granted
    cases origin with
    | source => exact granted
    | output _ => exact False.elim granted

def namedLedger508 : SourceLedger502 namedExample508 where
  done := fun _ => False
  backed := namedBacking508
  table := ⟨exactNamedRows508,[],[]⟩
  frames := []
  tableAttached := ⟨⟨fun _ h => h,fun _ none => False.elim (List.not_mem_nil none)⟩⟩
  released := by intro _ none; cases none
  visible := by
    intro e
    change e ∈ exactNamedRows508 ↔ _
    rw [backed_iff]
    exact ⟨fun eHere => ⟨.source,eHere,.source⟩,fun ⟨_,h,stage⟩ => by
      cases stage with
      | source => exact h
      | completed none => exact False.elim none⟩

def namedFrame508 : AuthoredBodyFrame393 namedExample508.old.state.core namedExample508.old.root :=
  let roster : OriginalRosterCell485 namedExample508 0 (0,declWithActualWhere508) :=
    (roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel)
  ⟨0,declWithActualWhere508,roster.2.2,List.mem_of_getElem? roster.1,
    ⟨fun _ _ => ⟨70,70,70⟩,fun _ _ => 80⟩,fun v => if v = 9 then ⟨21,21,21⟩ else ⟨51,51,51⟩⟩

def namedSite508 : OriginalResidualSite508 namedExample508 :=
  ⟨namedFrame508,0,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp (by decide +kernel),
    0,codeHead508,rfl,⟨0,0,0⟩,rfl,[(20,.var 7),(40,.var 8)],9,
    (read_head_fields_keeps_exact_written_order_and_binder508 ..).mp rfl,by simp,by decide⟩

def actualChild508 : I72.Request := ⟨[61,3,0],⟨8,[⟨21,21,21⟩],[]⟩⟩

def actualUse508 : OriginalResidualUse508 namedSite508 where
  clauseIndex := 0
  clause := clause508
  clauseAt := rfl
  argumentIndex := 0
  pattern := .var 9
  patternAt := rfl
  usesBinder := by decide
  child := actualChild508
  childAt := rfl
  childArgument := ⟨21,21,21⟩
  argumentAt := rfl

def modeWire508 (split destination : Nat) : NamedModeReceipt508 :=
  ⟨.nextRows (.authored 0) 2 (.endHere (.authored 1) 3),.authored split,.authored destination⟩

def namedWire508 (split destination : Nat) : NamedPaths508 :=
  ⟨modeWire508 split destination,modeWire508 split destination,modeWire508 split destination⟩

set_option maxHeartbeats 8000000 in
theorem exact_named_residual_uses_the_written_where_binder_not_an_alternate_name508 :
    checkNamedPaths508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact) (namedWire508 2 3) = true ∧
    checkNamedPaths508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact) (namedWire508 4 5) = false ∧
    checkNamedPaths508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact) (namedWire508 2 5) = false ∧
    actualUse508.key.actualChildArgument = (21,21,21) ∧
    actualUse508.key.child = [61,3,0] := by decide +kernel

theorem the_named_fixture_has_an_independent_exact_selected_input_receipt508 :
    OriginalNamedSubtraction508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact) :=
  (the_three_named_split_receipts_check_the_original_residual_name508 ..).mp
    ⟨namedWire508 2 3,exact_named_residual_uses_the_written_where_binder_not_an_alternate_name508.1⟩

theorem actual_residual_where_operand_is_originated_in_the_same_capture508 :
    G07WhereInputs508 actualUse508 := by
  refine .cons ⟨.variable 9,rfl,?_,?_,?_,?_⟩ .nil
  · intro n used
    have same : n = 9 := List.mem_singleton.mp used
    subst n
    exact ⟨.refl 21,.refl 21⟩
  · exact .capture (.refl 21) (.refl 21)
  · exact .capture (.refl 21) (.refl 21)
  · exact .capture (.refl 21) (.refl 21)

set_option maxHeartbeats 8000000 in
theorem actual_named_where_checks_original_slot_not_merely_equal_residual_bytes508 :
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      actualUse508.key (namedWire508 2 3) = true ∧
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      actualUse508.key (namedWire508 4 5) = false ∧
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      {actualUse508.key with actualChildArgument := (22,22,22)} (namedWire508 2 3) = false ∧
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      {actualUse508.key with child := [61,3,1]} (namedWire508 2 3) = false ∧
    checkNamedWhere508 namedLedger508 namedSite508 (shape508 .exact) (shape508 .exact)
      {actualUse508.key with clauseId := 45} (namedWire508 2 3) = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508
