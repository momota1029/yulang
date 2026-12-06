import Yulang.I138AstRelayAllRows672

/-!
# 独立 AST 対照

`relay 'e` の field `run` と `flip::coin()` を C672 の AST で直接構成する。
監査対象の fixture や生成物を入力に使わない。
-/

namespace SupervisorAudit.C672
open Dots.I138.C672
open Yulang
open Common (Occurrence Row rowEmpty rowLe)

/-- `relay 'e` の単相 field `run` の宣言。 -/
def relayDecl : Decl := ⟨42, 6, true⟩

/-- 効果族 `flip` の `coin : () -> bool`。 -/
def coinDecl : OpDecl := ⟨71, 13, .monoUnitBool, true⟩

/-- 実引数の `run` は slot 0、期待側は slot 1。slot 2 は未使用。 -/
def relay : Ast 3 where
  modules := [relayDecl]
  operations := [coinDecl]
  knownReceiver := 100
  signatureReceiver := 100
  actualNominal := 42
  expectedNominal := 42
  actualField := 6
  expectedField := 6
  actualRowBinder := 0
  expectedReturn := .row 1
  body := .perform 71 13

/-- 実戻り行は `{flip}`、期待行は全 occurrence、未使用位置は任意の行。 -/
def rows (spare : Row) : Fin 3 → Row := fun slot occurrence =>
  if slot = 0 then occurrence = (71, [])
  else if slot = 1 then True
  else spare occurrence

/-- 元の全位置で一致する、実行側のスキーム具体化がある。 -/
def Returned (a : Ast n) (assignment : Fin n → Row) : Prop :=
  ∃ scheme ∈ run a, ∃ params : Fin n → Row, scheme.instantiate params = assignment

/-- 構文と行の意味から、任意の未使用行を持つ正例を直接導く。 -/
theorem relayMeaning (spare : Row) : meaning relay (rows spare) := by
  simp [meaning, relay, relayDecl, coinDecl, shape, declaredAt, hasOperation,
    visiblePath, rows, nativeEffect, rowLe]

/-- 正例の実戻り行は期待行の真部分集合。 -/
theorem relayStrict (spare : Row) :
    rowLe (rows spare 0) (rows spare 1) ∧ ¬ rowLe (rows spare 1) (rows spare 0) := by
  refine ⟨by simp [rows, rowLe], ?_⟩
  intro reversed
  have unexpected := reversed (72, []) (by simp [rows])
  simp [rows] at unexpected

/-- 宣言的解を回収する。未使用行を含め、等号は割当て全体にかかる。 -/
theorem relayCompleteness (spare : Row) : Returned relay (rows spare) :=
  (all_rows 3 relay (rows spare)).mp (relayMeaning spare)

/-- 生成結果の具体的な辺と head を照合し、C672 の両方向定理を経由せずに求解する。 -/
theorem relaySolverWitness (spare : Row) : Returned relay (rows spare) := by
  let problem : CommonRowHeadFlow.Problem 3 := ⟨[.flow 0 1], [(0, (71, []))]⟩
  have compiled : run relay = CommonRowHeadSolver.solve problem := rfl
  have model : CommonRowHeadFlow.Models problem (rows spare) := by
    simp [CommonRowHeadFlow.Models, problem, RowFlowSchemes.FlatModels,
      RowFlowSchemes.FlatConstraint.Holds, Common.rowAlgebra, rows, rowLe]
  obtain ⟨mem, eqRows⟩ := CommonRowHeadSolver.model_retraction problem (rows spare) model
  rw [← compiled] at mem
  exact ⟨_, mem, rows spare, eqRows⟩

/-- 実行結果の任意の具体化は方向付き包含と `flip` の要求を満たす。 -/
theorem relaySoundness (scheme : CommonRowHeadFlow.Scheme 3) (mem : scheme ∈ run relay)
    (params : Fin 3 → Row) :
    scheme.instantiate params 0 (71, []) ∧
      rowLe (scheme.instantiate params 0) (scheme.instantiate params 1) := by
  have sem := (all_rows 3 relay (scheme.instantiate params)).mpr ⟨scheme, mem, params, rfl⟩
  exact ⟨sem.2.1.2, sem.2.2⟩

/-- 各自然数の族番号に対する符号付き occurrence を含む未使用行も回収する。 -/
theorem infiniteSpare :
    ∃ scheme ∈ run relay, ∃ params : Fin 3 → Row,
      ∀ family : Nat, scheme.instantiate params 2 (family, [-1]) := by
  obtain ⟨scheme, mem, params, eqRows⟩ := relayCompleteness (fun occ => occ.2 = [-1])
  refine ⟨scheme, mem, params, ?_⟩
  intro family
  rw [eqRows]
  simp [rows]

/-- 期待側の明示空上限は、必須の `flip` と両立しない。 -/
theorem emptyUpperRejects :
    (run { relay with expectedReturn := .empty }).isEmpty = true ∧
    ∀ assignment, ¬ meaning { relay with expectedReturn := .empty } assignment := by
  refine ⟨by decide, ?_⟩
  intro assignment sem
  exact sem.2.2 (71, []) sem.2.1.2

/-- 同じ族の別 operation があっても、未宣言の呼び出しは拒否される。 -/
theorem missingOperationRejects :
    (run { relay with body := .perform 71 14 }).isEmpty = true ∧
    ∀ assignment, ¬ meaning { relay with body := .perform 71 14 } assignment := by
  refine ⟨by decide, ?_⟩
  intro assignment sem
  have visible := sem.2.1.1
  simp [hasOperation, visiblePath, relay, coinDecl] at visible

/-- 純粋本体には空上限と両立する割当てがあり、他の行は自由。 -/
theorem pureBodyAllowsEmptyUpper (spare : Row) :
    Returned { relay with body := .truth, expectedReturn := .empty }
      (fun slot => if slot = 0 then rowEmpty else spare) := by
  apply (all_rows _ _ _).mp
  simp [meaning, relay, relayDecl, shape, declaredAt, rowLe]

/-- 純粋本体の実戻り行も、変数上限では非空にできる。 -/
theorem pureBodyAllowsNonemptyReturn (spare : Row) :
    Returned { relay with body := .truth } (rows spare) := by
  apply (all_rows _ _ _).mp
  exact ⟨(relayMeaning spare).1, trivial, (relayMeaning spare).2.2⟩

/-- 無関係な可視宣言の追加前後で、返されるスキーム列自体が一致する。 -/
theorem unrelatedDeclaration :
    run { relay with modules := ⟨43, 6, true⟩ :: relay.modules } = run relay := rfl

#print axioms relayMeaning
#print axioms relayStrict
#print axioms relaySolverWitness
#print axioms relaySoundness
#print axioms relayCompleteness
#print axioms infiniteSpare
#print axioms emptyUpperRejects
#print axioms missingOperationRejects
#print axioms pureBodyAllowsEmptyUpper
#print axioms pureBodyAllowsNonemptyReturn
#print axioms unrelatedDeclaration

end SupervisorAudit.C672
