import Yulang.CommonRowHeadSolver

namespace Dots.I138.C672
open Yulang
open Common (Row Occurrence rowLe rowEmpty)
open CommonRowHeadFlow (Problem Scheme Models)
open RowFlowSchemes (FlatConstraint FlatModels)

inductive Body where
  | truth
  | perform (family operation : Nat)
  deriving DecidableEq

inductive Signature where
  | monoUnitBool
  | other
  deriving DecidableEq

structure OpDecl where
  family : Nat
  operation : Nat
  sig : Signature
  visible : Bool
  deriving DecidableEq

/-- Authored single-return-row, non-recursive nominal declaration. The
shape constructor already fixes its one unit-to-Bool field and row formal. -/
structure Decl where
  nominal : Nat
  field : Nat
  visible : Bool
  deriving DecidableEq

inductive Upper (n : Nat) where
  | row (userBinder : Fin n)
  | empty
  deriving DecidableEq

/-- Source-level argument applications instantiate the one declared row
formal by a lexical row variable or the written empty expected row. -/
structure Ast (n : Nat) where
  modules : List Decl
  operations : List OpDecl
  knownReceiver : Nat
  signatureReceiver : Nat
  actualNominal : Nat
  expectedNominal : Nat
  actualField : Nat
  expectedField : Nat
  actualRowBinder : Fin n
  expectedReturn : Upper n
  body : Body

def nominalField (a : Ast n) (d : Decl) : Bool :=
  d.nominal == a.actualNominal && d.field == a.actualField && d.visible

def declaredAt (a : Ast n) (d : Decl) : Prop :=
  d.nominal = a.actualNominal ∧ d.field = a.actualField ∧ d.visible = true

instance (a : Ast n) (d : Decl) : Decidable (declaredAt a d) := by
  unfold declaredAt; infer_instance

theorem finder_matches_declarations (a : Ast n) :
    a.modules.filter (fun d => decide (declaredAt a d)) =
      a.modules.filter (nominalField a) := by
  apply congrArg (fun predicate => a.modules.filter predicate)
  funext d
  apply Bool.eq_iff_iff.mpr
  simp [declaredAt,nominalField,and_assoc]

def shape (a : Ast n) : Prop :=
  a.knownReceiver = a.signatureReceiver ∧ a.actualNominal = a.expectedNominal ∧
    a.actualField = a.expectedField ∧
    ∃ d, a.modules.filter (fun d => decide (declaredAt a d)) = [d]

def shapeCheck (a : Ast n) : Bool :=
  a.knownReceiver == a.signatureReceiver && a.actualNominal == a.expectedNominal &&
    a.actualField == a.expectedField &&
      (match a.modules.filter (nominalField a) with | [_] => true | _ => false)

theorem shape_exact (a : Ast n) : shapeCheck a = true ↔ shape a := by
  unfold shapeCheck shape
  rw [finder_matches_declarations]
  cases h : a.modules.filter (nominalField a) with
  | nil => simp
  | cons x xs =>
    cases xs <;> simp [and_assoc]

def nativeEffect (family : Nat) : Occurrence := (family,[])

def visiblePath (family operation : Nat) (d : OpDecl) : Prop :=
  d.family = family ∧ d.operation = operation ∧ d.visible = true

instance (family operation : Nat) (d : OpDecl) : Decidable (visiblePath family operation d) := by
  unfold visiblePath; infer_instance

def hasOperation (a : Ast n) (family operation : Nat) : Prop :=
  ∃ d, a.operations.filter (fun d => decide (visiblePath family operation d)) = [d] ∧
    d.sig = .monoUnitBool

def operationCheck (a : Ast n) (family operation : Nat) : Bool :=
  match a.operations.filter (fun d => d.family == family && d.operation == operation && d.visible) with
  | [d] => d.sig == .monoUnitBool
  | _ => false

theorem operation_exact (a : Ast n) (f o : Nat) :
    operationCheck a f o = true ↔ hasOperation a f o := by
  have pass : a.operations.filter (fun d => decide (visiblePath f o d)) =
      a.operations.filter (fun d => d.family == f && d.operation == o && d.visible) := by
    apply congrArg (fun p => a.operations.filter p)
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [visiblePath,and_assoc]
  unfold hasOperation operationCheck
  rw [pass]
  cases a.operations.filter (fun d => d.family == f && d.operation == o && d.visible) with
  | nil => simp
  | cons x xs =>
    cases xs <;> simp

def meaning (a : Ast n) (rows : Fin n → Row) : Prop :=
  shape a ∧
  (match a.body with
   | .truth => True
   | .perform f o => hasOperation a f o ∧ rows a.actualRowBinder (nativeEffect f)) ∧
  match a.expectedReturn with
  | .row upper => rowLe (rows a.actualRowBinder) (rows upper)
  | .empty => rowLe (rows a.actualRowBinder) rowEmpty

def generatedFlow (a : Ast n) : FlatConstraint n :=
  match a.expectedReturn with
  | .row upper => .flow a.actualRowBinder upper
  | .empty => .pure a.actualRowBinder

def compile (a : Ast n) : Option (Problem n) :=
  if shapeCheck a then
    match a.body with
    | .truth => some ⟨[generatedFlow a],[]⟩
    | .perform f o =>
      if operationCheck a f o then some ⟨[generatedFlow a],[(a.actualRowBinder,nativeEffect f)]⟩
      else none
  else none

def run (a : Ast n) : List (Scheme n) :=
  (compile a).elim [] CommonRowHeadSolver.solve

/-- Fixed I-138 statement: all unrestricted Common assignments on the
authored row binders, and only those satisfying the declarative AST relation. -/
def ScopedAstRelayAllRowsI138C672 : Prop :=
  ∀ n (a : Ast n) (rows : Fin n → Row),
    meaning a rows ↔
      ∃ scheme ∈ run a, ∃ parameters : Fin n → Row,
        scheme.instantiate parameters = rows

theorem generated_flow_exact (a : Ast n) (rows : Fin n → Row) :
    FlatModels Common.rowAlgebra [generatedFlow a] rows ↔
      (match a.expectedReturn with
       | .row upper => rowLe (rows a.actualRowBinder) (rows upper)
       | .empty => rowLe (rows a.actualRowBinder) rowEmpty) := by
  cases e : a.expectedReturn <;> simp [generatedFlow,e,FlatModels,FlatConstraint.Holds,Common.rowAlgebra]

theorem all_rows : ScopedAstRelayAllRowsI138C672 := by
  intro n a rows
  have sh := shape_exact a
  have fl := generated_flow_exact a rows
  by_cases s : shapeCheck a = true
  · have good := sh.mp s
    cases b : a.body with
    | truth =>
      simp only [meaning,good,true_and,b,run,compile,s,ite_true,Option.elim_some]
      rw [← CommonRowHeadSolver.solve_all_instances_exact]
      simp [Models,fl]
    | perform f o =>
      by_cases op : operationCheck a f o = true
      · have ok := (operation_exact _ _ _).mp op
        simp only [meaning,good,true_and,b,ok,run,compile,s,op,ite_true,Option.elim_some]
        rw [← CommonRowHeadSolver.solve_all_instances_exact]
        simp [Models,fl,and_comm]
      · have fail : ¬ hasOperation a f o := fun h => op ((operation_exact _ _ _).mpr h)
        simp [meaning,b,fail,run,compile,s,op]
  · have fail : ¬ shape a := fun h => s (sh.mpr h)
    simp [meaning,fail,compile,run,s]

namespace Fixture

def relay : Ast 3 :=
  ⟨[⟨20,1,true⟩], [⟨7,9,.monoUnitBool,true⟩], 11,11,20,20,1,1,0,.row 1,.perform 7 9⟩

def rows : Fin 3 → Row := fun slot atom =>
  if slot = 0 then atom = nativeEffect 7 else True

theorem fixture_scope : shape relay := (shape_exact relay).mp (by decide)

theorem fixture_strict : ¬ rowLe (rows 1) (rows 0) := by
  intro back
  have no := back (8,[]) (by simp [rows])
  simp [rows,nativeEffect] at no

theorem fixture_inhabits_statement :
    ∃ scheme ∈ run relay, ∃ params : Fin 3 → Row, scheme.instantiate params = rows := by
  apply (all_rows 3 relay rows).mp
  refine ⟨fixture_scope,⟨(operation_exact _ _ _).mp (by decide),by simp [relay,rows]⟩,?_⟩
  simp [relay,rowLe,rows]

theorem pure_expected_has_no_solution : (run {relay with expectedReturn := .empty}).isEmpty = true := by
  decide

theorem missing_operation_has_no_solution : (run {relay with body := .perform 7 10}).isEmpty = true := by
  decide

theorem pure_body_allows_pure_expected :
    (run {relay with expectedReturn := .empty, body := .truth}).isEmpty = false := by
  decide

theorem unrelated_decl_keeps_the_fixture :
    (run {relay with modules := ⟨99,5,true⟩ :: relay.modules}).isEmpty = false := by
  decide

theorem unconstrained_slot_is_not_defaulted :
    ∃ scheme ∈ run relay, ∃ params : Fin 3 → Row, scheme.instantiate params 2 (8,[]) := by
  obtain ⟨s,hs,p,hp⟩ := fixture_inhabits_statement
  exact ⟨s,hs,p,by rw [hp]; simp [rows]⟩

end Fixture

#print axioms finder_matches_declarations
#print axioms shape_exact
#print axioms operation_exact
#print axioms generated_flow_exact
#print axioms all_rows
#print axioms Fixture.fixture_scope
#print axioms Fixture.fixture_strict
#print axioms Fixture.fixture_inhabits_statement
#print axioms Fixture.pure_expected_has_no_solution
#print axioms Fixture.missing_operation_has_no_solution
#print axioms Fixture.pure_body_allows_pure_expected
#print axioms Fixture.unrelated_decl_keeps_the_fixture
#print axioms Fixture.unconstrained_slot_is_not_defaulted
end Dots.I138.C672
