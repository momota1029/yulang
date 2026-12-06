import Fixtures

/-!
# 逆向き・共有・宣言表現へのプローブ

fixture の AST を変更する。宣言的判断と solver の応答をそれぞれ観測する。
-/

namespace SupervisorAudit.C672
open Dots.I138.C672
open Yulang
open Common (Row rowLe)

/-- 逆向きの包含だけを満たす割当て。実戻り行に余分な族がある。 -/
def reversedRows : Fin 3 → Row := fun slot occurrence =>
  if slot = 0 then True else occurrence = (71, [])

/-- 逆向きの包含は成立するが、元の AST の解として回収されない。 -/
theorem reversedEdgeRejects :
    rowLe (reversedRows 1) (reversedRows 0) ∧
    ¬ meaning relay reversedRows ∧ ¬ Returned relay reversedRows := by
  have noMeaning : ¬ meaning relay reversedRows := by
    intro sem
    have extra := sem.2.2 (72, []) (by simp [reversedRows, relay])
    simp [reversedRows] at extra
  exact ⟨by simp [reversedRows, rowLe], noMeaning,
    fun inst => noMeaning ((all_rows 3 relay reversedRows).mpr inst)⟩

/-- 同じ字句位置の再利用は一つの slot の自己辺になる。 -/
theorem sharedBinderEdge :
    generatedFlow { relay with expectedReturn := .row 0 } = .flow 0 0 := rfl

/-- 同じ binder を使った場合も、全位置の割当てをそのまま回収する。 -/
theorem sharedBinderInstances (assignment : Fin 3 → Row) :
    Returned { relay with expectedReturn := .row 0 } assignment ↔ assignment 0 (71, []) := by
  unfold Returned
  rw [← all_rows 3 { relay with expectedReturn := .row 0 } assignment]
  have base := relayMeaning Common.rowEmpty
  exact ⟨fun sem => sem.2.1.2, fun required =>
    ⟨base.1, ⟨base.2.1.1, required⟩, Common.rowLe_refl _⟩⟩

/-- 同じ family の、呼ばれていない別の operation。 -/
def otherCoin : OpDecl := ⟨71, 14, .monoUnitBool, true⟩

/-- 別 operation の追加で解は変わらず、必須 head は族の occurrence 一つ。 -/
theorem secondOperationAddsNoHead :
    run { relay with operations := [otherCoin, coinDecl] } = run relay ∧
    compile { relay with operations := [otherCoin, coinDecl] } =
      some ⟨[.flow 0 1], [(0, (71, []))]⟩ := ⟨rfl, rfl⟩

/-- 族に別の operation があっても、呼んだ operation の可視性・署名は必要。 -/
theorem visibleSignatureIsRequired :
    (run { relay with operations := [otherCoin, { coinDecl with visible := false }] }).isEmpty = true ∧
    (run { relay with operations := [otherCoin, { coinDecl with sig := .other }] }).isEmpty = true := by
  exact ⟨by decide, by decide⟩

/-- 名目番号が同じで field が違う可視行を、宣言表に追加しても通過する。 -/
theorem sameNominalDifferentFieldPasses :
    shape { relay with modules := [relayDecl, ⟨42, 8, true⟩] } ∧
    run { relay with modules := [relayDecl, ⟨42, 8, true⟩] } = run relay := by
  refine ⟨?_, rfl⟩
  simp [shape, relay, relayDecl, declaredAt]

/-- 受け手番号を両方とも未知の番号に取り替えても宣言の探索は増えない。
片方だけを取り替えると、番号の不一致で拒否される。 -/
theorem receiverNumbersOnly :
    run { relay with knownReceiver := 777, signatureReceiver := 777 } = run relay ∧
    (run { relay with knownReceiver := 777 }).isEmpty = true := ⟨rfl, by decide⟩

/-- 著者が一度も参照しない slot を AST 上で増やせる。 -/
def withExtraSlot : Ast 4 where
  modules := relay.modules
  operations := relay.operations
  knownReceiver := relay.knownReceiver
  signatureReceiver := relay.signatureReceiver
  actualNominal := relay.actualNominal
  expectedNominal := relay.expectedNominal
  actualField := relay.actualField
  expectedField := relay.expectedField
  actualRowBinder := 0
  expectedReturn := .row 1
  body := relay.body

/-- binder 宣言を追加する欄がなくても、量化対象に一位置が増える。 -/
theorem extraSlotIsFree (extra : Row) :
    ∃ assignment, assignment 3 = extra ∧ meaning withExtraSlot assignment ∧
      Returned withExtraSlot assignment := by
  let assignment : Fin 4 → Row := fun slot occurrence =>
    if slot = 0 then occurrence = (71, [])
    else if slot = 1 then True
    else extra occurrence
  have declared : meaning withExtraSlot assignment := by
    simp [withExtraSlot, assignment, meaning, relay, relayDecl, coinDecl, shape, declaredAt,
      hasOperation, visiblePath, nativeEffect, rowLe]
  exact ⟨assignment, rfl, declared, (all_rows 4 _ _).mp declared⟩

#print axioms reversedEdgeRejects
#print axioms sharedBinderEdge
#print axioms sharedBinderInstances
#print axioms secondOperationAddsNoHead
#print axioms visibleSignatureIsRequired
#print axioms sameNominalDifferentFieldPasses
#print axioms receiverNumbersOnly
#print axioms extraSlotIsFree

end SupervisorAudit.C672
