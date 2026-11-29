import Yulang.GeneralDeclarativeI65I74ResidualEnvelope508
import Yulang.GeneralDeclarativeI65I74SourceSupplyNativeCenterCounterexample503

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508
open GeneralDeclarativeI65 (B6OccurrenceAtlas401)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessSparseVariance357 (compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open GeneralDeclarativeOrigins321 (Supported restriction backed_iff)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (FullProblem liftProblem)
open SourceSupport502 (SourceLedger502)
open SourceSupport502.NativeCenter503 (fixedModes503)
open Checker408 (Problem)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordResidual323 (withTail)
open CommonRoleCanonicalRows (Row)

inductive Finish508 where
  | exact
  | width
  | delayed

def endCode508 : Finish508 → Expr
  | .exact => .primitive .exactEmpty []
  | .width => .primitive .emptyRecord []
  | .delayed => .variable 99

def int508 : Expr := .primitive (.scalar .int) []
def str508 : Expr := .primitive (.scalar .str) []
def front508 : Row Expr := [(20,int508),(30,str508)]
def tail508 : Row Expr := [(40,int508),(20,str508),(50,int508)]
def codeHead508 : GeneralDeclarationPatterns.Pattern :=
  .record 20 (.var 7) (.record 40 (.var 8) (.var 9))

def decl508 : Declaration := ⟨81,7,[codeHead508],[],[],[]⟩

def bundle508 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,1,[]⟩]⟩,[decl508]⟩

def frontRow508 : Equation := ⟨0,withTail front508 (.variable 3)⟩
def backRow508 (finish : Finish508) : Equation := ⟨3,withTail tail508 (endCode508 finish)⟩
def rawRow508 : Equation := ⟨0,.variant 55 (.variable 0)⟩
def rows508 (finish : Finish508) (cyclic : Bool) : List Equation :=
  frontRow508 :: backRow508 finish :: if cyclic then [rawRow508] else []

def build508 (finish : Finish508) (cyclic : Bool) : Option Problem := do
  let c ← compile fixedModes503
  let b ← GeneralSourceMetadataBareBundle291.compile bundle508
  let env : Environment := ⟨0,0,0,fixedModes503,c,b⟩
  let st : GeneralDeclarativeI65.State :=
    ⟨⟨env,⟨⟨[],[]⟩,rows508 finish cyclic⟩,[]⟩,List.replicate 10 [],[],[]⟩
  let atlas : B6OccurrenceAtlas401 st := ⟨fun _ _ _ _ => none⟩
  pure ⟨⟨st,atlas⟩,⟨[61,3],⟨7,[⟨0,0,0⟩],[]⟩⟩⟩

def example508 (finish : Finish508) (cyclic : Bool) : FullProblem :=
  liftProblem ((build508 finish cyclic).get (by cases finish <;> cases cyclic <;> decide +kernel))

def done508 (hasRelease : Bool) (owner : Nat) : Prop := hasRelease = true ∧ owner = 77

def table508 (finish : Finish508) (released : Bool) : Table :=
  ⟨[frontRow508],[(backRow508 finish,77)],if released then [77] else []⟩

def backing508 (finish : Finish508) (cyclic released : Bool) :
    Supported (example508 finish cyclic).old.state.core.current.ordinary (done508 released) where
  derivesFrom row
    | .source => row = frontRow508
    | .output owner => row = backRow508 finish ∧ owner = 77
  ordinary := by
    intro row origin atRow
    cases origin with
    | source => subst row; exact List.mem_cons_self
    | output o =>
      obtain ⟨rfl,rfl⟩ := atRow
      exact List.mem_cons_of_mem _ List.mem_cons_self

def ledger508 (finish : Finish508) (cyclic released : Bool) : SourceLedger502 (example508 finish cyclic) where
  done := done508 released
  backed := backing508 finish cyclic released
  table := table508 finish released
  frames := []
  tableAttached := ⟨⟨fun e seen => by
    obtain rfl := List.mem_singleton.mp seen
    exact List.mem_cons_self,fun e seen => by
    obtain rfl := List.mem_singleton.mp seen
    exact List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  released := by
    intro e seen
    obtain rfl := List.mem_singleton.mp seen
    cases released <;> simp [table508,done508]
  visible := by
    intro e
    rw [backed_iff]
    have visible : e ∈ GeneralDeclarativeWitnessOrigins350.visible (table508 finish released) ↔
        e = frontRow508 ∨ released = true ∧ e = backRow508 finish := by
      cases released <;> simp [table508,GeneralDeclarativeWitnessOrigins350.visible]
    rw [visible]
    constructor
    · rintro (rfl|⟨done,rfl⟩)
      · exact ⟨.source,rfl,.source⟩
      · exact ⟨.output 77,⟨rfl,rfl⟩,.completed ⟨done,rfl⟩⟩
    · rintro ⟨origin,physical,stage⟩
      cases stage with
      | source => exact Or.inl physical
      | completed done => exact Or.inr ⟨done.1,physical.1⟩

def key508 : G07ValueKey508 := ⟨[61,3],0,0,0,(0,0,0),9,[20,40]⟩
def lowPath508 (owner : Nat := 77) : EndpointPath508 :=
  .nextRows (.authored 0) 2 (.endHere (.produced 0 owner) 3)
def valueWire508 (owner : Nat := 77) : G07Wire508 :=
  encodeValuePaths508 key508 ⟨lowPath508 owner,lowPath508 owner⟩
def shape508 (finish : Finish508) : EndpointShape508 :=
  ⟨front508++tail508,endCode508 finish,[(20,int508),(40,int508)]⟩
def report508 (finish : Finish508) : G07Report508 :=
  .values key508 (shape508 finish) (shape508 finish)

set_option maxHeartbeats 8000000 in
theorem actual_five_row_reads_accept_exact_width_and_delayed_sources508 (finish : Finish508) :
    checkResidualScope508 (ledger508 finish false true) (.inr (report508 finish))
      (.inr (valueWire508 77)) = true := by cases finish <;> decide +kernel

theorem printed_fixture_keeps_only_unrequested_labels_and_does_not_revive_shadow508 :
    (shape508 .exact).remainder key508.removed = some ([(30,str508),(50,int508)],.exact) ∧
    (shape508 .width).remainder key508.removed = some ([(30,str508),(50,int508)],.width) ∧
    (shape508 .delayed).remainder key508.removed = none := by exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 8000000 in
theorem wrong_owner_unreleased_tail_and_fabricated_rows_are_rejected508 :
    checkResidualScope508 (ledger508 .exact false true) (.inr (report508 .exact))
      (.inr (valueWire508 78)) = false ∧
    checkResidualScope508 (ledger508 .exact false false) (.inr (report508 .exact))
      (.inr (valueWire508 77)) = false ∧
    checkResidualScope508 (ledger508 .exact false true)
      (.inr (.values key508 (shape508 .width) (shape508 .exact))) (.inr (valueWire508 77)) = false ∧
    checkResidualScope508 (ledger508 .exact false true)
      (.inr (.values key508 {shape508 .exact with fields := [(20,str508),(40,int508)]} (shape508 .exact)))
      (.inr (valueWire508 77)) = false := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem same_record_source_cannot_override_an_actual_raw_cycle508 :
    checkResidualScope508 (ledger508 .exact true true) (.inr (report508 .exact))
      (.inr (valueWire508 77)) = false ∧
    checkResidualScope508 (ledger508 .exact true true) (.inr .rawRoot) (.inr ⟨[],[],[]⟩) = true := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508.Fixture508
