import Yulang.I139DeclaredAstRelayAllRows673

/-!
# 元の宣言から組み立てる独立 fixture

実引数の `Relay 'e` の `run` は `flip::coin()` を呼ぶ。
期待側の行には別の head も入れ、未使用の宣言には全 occurrence を割り当てる。
-/

namespace SupervisorAudit.C673
open Dots.I139.C673
open Yulang.Common (Occurrence Row rowEmpty rowLe)

/-- 元の fixture と異なる family トークンを使う。 -/
def flip : Nat := 17
/-- 正しい単相署名を持つ可視 operation。 -/
def coin : OperationDecl := ⟨"coin", true, .monoPureUnitBool⟩
/-- Relay の行 formal を戻り行に使う可視 field。 -/
def runField : FieldDecl := ⟨"run", true, .monoUnitBool "'e"⟩
/-- 期待行を宣言名で参照する受け手の署名。 -/
def receiver : ReceiverDecl := ⟨"accept", "Relay", .named "'upper"⟩

/-- 可視 module の下に受け手宣言を置く。 -/
def receiverTree (r : ReceiverDecl) : ModuleTree :=
  .moduleNode "clients" true (.leaf true (.receiver r))

/-- 行 formal を一つ持つ名目宣言。 -/
def nominal (fields : List FieldDecl) : NominalDecl :=
  ⟨"Relay", ⟨"'e"⟩, fields⟩

/-- 指定した field の名目宣言を木の葉として置く。 -/
def nominalTree (fields : List FieldDecl) : ModuleTree :=
  .leaf true (.nominal (nominal fields))

/-- 指定したトークンと operation を持つ族宣言を木の葉として置く。 -/
def familyTree (symbol : Nat) (operations : List OperationDecl) : ModuleTree :=
  .leaf true (.family ⟨symbol, operations⟩)

/-- 受け手・名目型・族の宣言木を結合する。 -/
def withTrees (recv nominal family : ModuleTree) : ModuleTree :=
  .beside recv (.beside nominal family)

/-- 三つの元 binder 宣言を持つ基準呼び出し。 -/
def relay : Ast :=
  ⟨withTrees (receiverTree receiver) (nominalTree [runField])
      (familyTree flip [coin]),
    [⟨"'actual"⟩, ⟨"'upper"⟩, ⟨"'unused"⟩],
    ⟨"accept", "run", ⟨"Relay", "'actual", .perform flip "coin"⟩⟩⟩

/-- 基準 AST で実引数の戻り行を宣言する位置。 -/
def actual : Positions relay := ⟨0, by decide⟩
/-- 基準 AST で期待戻り行を宣言する位置。 -/
def upper : Positions relay := ⟨1, by decide⟩
/-- 基準 AST でどの参照からも使われない宣言位置。 -/
def unused : Positions relay := ⟨2, by decide⟩
/-- coin の呼び出しが要求する型引数なしの occurrence。 -/
def flipHead : Occurrence := (flip, [])
/-- 期待側だけに入れる別の occurrence。 -/
def otherHead : Occurrence := (18, [])

/-- 基準の実戻り行は flip の occurrence だけを持つ。 -/
def actualRow : Row := fun h => h = flipHead
/-- 基準の期待戻り行は二つの occurrence を持つ。 -/
def upperRow : Row := fun h => h = flipHead ∨ h = otherHead
/-- 実側・期待側・未使用位置への基準の割当て。 -/
def rows : Positions relay → Row := fun i =>
  if i = actual then actualRow else if i = upper then upperRow else fun _ => True

/-- 判定器からの変換を使わず、宣言関係の導入規則で解決の導出を作る。 -/
theorem relayResolves : ResolvedAt relay ⟨actual, .named upper, some flipHead⟩ := by
  refine ⟨by decide, receiver, ⟨?_, rfl, nominal [runField], runField, ?_, ?_, rfl⟩,
    ?_, ?_, ?_⟩
  · exact .head rfl (by change ∀ x ∈ ([] : List ReceiverDecl), _; simp)
  · exact .head rfl (by change ∀ x ∈ ([] : List NominalDecl), _; simp)
  · exact .head ⟨rfl, rfl⟩ (by simp)
  · exact .head rfl (by decide)
  · exact .skip (by decide) (.head rfl (by decide))
  · exact ⟨_, coin, .head rfl (by simp), .head ⟨rfl, rfl⟩ (by simp), rfl, rfl⟩

/-- 実際の行は期待する行の真部分集合で、宣言的判断が成立する。 -/
theorem relayMeaning : meaning relay rows := by
  refine ⟨_, relayResolves, ?_, ?_⟩
  · change rowLe (rows actual) (rows upper)
    intro h actualHas
    have eq : h = flipHead := by simpa [rows, actualRow] using actualHas
    simp [rows, upperRow, show upper ≠ actual by decide, eq]
  · change rows actual flipHead
    simp [rows, actualRow]

/-- 別の occurrence は期待戻り行にだけ属するため、逆向きの包含は成立しない。 -/
theorem strictUpper : ¬ rowLe (rows upper) (rows actual) := by
  intro reverse
  have actualHas := reverse otherHead (by
    simp [rows, upperRow, show upper ≠ actual by decide])
  have : otherHead = flipHead := by simpa [rows, actualRow] using actualHas
  exact (by decide : otherHead ≠ flipHead) this

/-- 宣言的な割当てを返却スキームから全位置で回収できる。 -/
theorem relayComplete :
    ∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = rows :=
  (all_rows relay rows).mp relayMeaning

/-- 返却スキームの任意の具体化を宣言的判断へ戻せる。 -/
theorem relaySound (s) (returned : s ∈ run relay) (p : Positions relay → Row) :
    meaning relay (s.instantiate p) :=
  (all_rows relay _).mpr ⟨s, returned, p, rfl⟩

/-- 基準の未使用行は任意の occurrence を含む。 -/
theorem unusedIsOpen (h : Occurrence) : rows unused h := by
  simp [rows, show unused ≠ actual by decide, show unused ≠ upper by decide]

/-- 実行結果が空の AST について、任意の元割当てを宣言側でも排除する。 -/
theorem rejectedMeaning (a : Ast) (noSchemes : run a = []) (r : Positions a → Row) :
    ¬ meaning a r := by
  intro h
  obtain ⟨s, returned, _, _⟩ := (all_rows a r).mp h
  simp [noSchemes] at returned

/-- 行の選択と必要な head を既知の AST の解決結果から読み戻す。 -/
theorem meaningAt {a : Ast} {d : Resolved a} (resolved : lower a = some d)
    (r : Positions a → Row) :
    meaning a r ↔ UpperHolds r d.argument d.upper ∧ EffectHolds (r d.argument) d.effect := by
  simp [meaning, ← lower_exact, resolved]

end SupervisorAudit.C673
