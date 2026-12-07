import Yulang.I141ResolvedCoreSound676

/-!
# Independent AST controls for I-141 / C676

All controls call the frozen public inference entry. The pure consumers are
closed computation contracts in the Lean core. Table positions and effect
keys are deliberately different numbers.
-/
namespace Yulang.I141.SupervisorAuditC676

open C675 C676
open Core.PresenceGeneration (Comp CompTerm RowTerm)
open CommonEffectRequestGeneration (Computation Declaration)
open CommonEffectRecursiveSource (Typing)

private def ping : Declaration Empty := ⟨0, 19, [], .base .unit, .base .bool⟩
private def pong : Declaration Empty := ⟨0, 23, [], .base .unit, .base .bool⟩
private def echo : Declaration Empty :=
  ⟨1, 31, [], .var (.inr 0), .var (.inr 0)⟩

private def pureGate (type : Inference.Base) : CompTerm Empty :=
  let t : CompTerm Empty := CompTerm.pure (.base type)
  CompTerm.pure (CompTerm.arrow t t)

private def action : Resolved 1 := .request 0 (.lit .unit)

private def judgement (e : Resolved 1) : Input 1 := ⟨[ping, pong], [], e⟩

private def atPureBool (e : Resolved 1) : Input 1 :=
  ⟨[ping, pong], [pureGate .bool], .app (.var 0) e⟩

private def handles (op : Nat) (e arm : Resolved 1) : Resolved 1 :=
  .handler .all op e (.var 0) arm

private def effectfulApp : Input 1 :=
  judgement (.app (.lam (.var 0)) action)

private def recordField : Input 1 :=
  atPureBool (.field 7 (.record 7 (.lit .bool) (.record 8 (.lit .int) .emptyRecord)))

private def variantValue : Input 1 := judgement (.variant 7 (.lit .bool))

private def polymorphicValue : Resolved 1 := .lam (.var 0)

private def usesAtTwoTypes : Resolved 1 :=
  .pair (.app (.var 1) (.app (.var 0) (.lit .bool)))
    (.app (.var 2) (.app (.var 0) (.lit .int)))

private def letInput (value : Resolved 1) : Input 1 :=
  ⟨[ping, pong], [pureGate .bool, pureGate .int], .letE value usesAtTwoTypes⟩

private def returnsAlternatives (input : Input scopes) : Bool :=
  !(infer input).alternatives.isEmpty

private def rejects (input : Input scopes) : Bool :=
  match infer input with
  | .rejected => true
  | _ => false

private def defers (input : Input scopes) : Bool :=
  match infer input with
  | .deferred _ => true
  | _ => false

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

-- Positive membership, paired with AST edits that destroy the typing.
#guard returnsAlternatives effectfulApp
#guard returnsAlternatives (atPureBool (handles 0 action (.lit .bool)))
#guard returnsAlternatives recordField
#guard returnsAlternatives variantValue
#guard returnsAlternatives (letInput polymorphicValue)
#guard rejects (judgement (.app (.lit .int) action))
#guard rejects (judgement (.request 0 (.lit .int)))
#guard rejects (atPureBool (.field 7 (.variant 7 (.lit .bool))))
#guard rejects (atPureBool (.field 7 (.record 7 (.lit .int)
  (.record 7 (.lit .bool) .emptyRecord))))
#guard rejects (letInput (.app polymorphicValue polymorphicValue))
#guard returnsAlternatives (judgement (.letE action (.lit .bool)))
#guard rejects (atPureBool (.letE action (.lit .bool)))

-- Matching key disappears from the action only. An unrelated key, a
-- re-emission, and an arm's application of the shallow continuation remain.
#guard rejects (atPureBool (handles 1 action (.lit .bool)))
#guard rejects (atPureBool (handles 0 action action))
#guard rejects (atPureBool (handles 0 action (.app (.var 1) (.lit .bool))))
private def deniedArm : Resolved 1 := .handler (.only [23]) 0 action (.var 0) (.lit .bool)
#guard rejects (atPureBool deniedArm)
example : deniedArm.coreView = (handles 0 action (.lit .bool)).coreView := rfl

private def protectedAction : Resolved 1 := .boundary (.protect 0 (.only [])) action
#guard rejects (atPureBool (handles 0 protectedAction (.lit .bool)))
#guard returnsAlternatives (atPureBool (handles 0
  (.boundary (.release 0 (.only [])) protectedAction) (.lit .bool)))

-- A malformed name-to-key map can identify two distinct declaration positions.
-- This changes no arm or request reference, only the declaration key.
private def collidedKeys : Input 1 :=
  ⟨[ping, { pong with key := ping.key }], [pureGate .bool],
    .app (.var 0) (handles 1 action (.lit .bool))⟩

#guard collidedKeys.declarations.wellKinded
#guard returnsAlternatives collidedKeys

-- Compare a handler with a rigid operation-local variable and the monomorphic case.
private def handlesEcho : Input 1 :=
  ⟨[echo], [], handles 0 (.request 0 (.lit .bool)) (.app (.var 1) (.var 0))⟩
private def returnsEchoPayload : Input 1 :=
  ⟨[echo], [], handles 0 (.request 0 (.lit .bool)) (.var 0)⟩

#guard defers handlesEcho
#guard returnsAlternatives returnsEchoPayload

private def echoSignature := CommonEffectDeclarationInterpretation.interpret Empty.elim echo

private def echoRow : Common.Row := (CommonSignedRows.commonAlgebra 1).head 31
private def boolOutput : Computation := (.base .bool, echoRow)

private theorem compRefl (c : Computation) : Comp.le Common.model c c :=
  ⟨Common.subtype_refl _, Common.rowLe_refl _⟩

private theorem echoTyped : Declarative handlesEcho boolOutput := by
  change Typing [echoSignature] [] _ boolOutput
  refine .handler (signature := echoSignature) (input := boolOutput)
    (returned := Comp.pure Common.model (.base .bool))
    (operated := fun _ => boolOutput) rfl rfl ?_ ?_ ?_ ?_ ?_
  · refine .request (signature := echoSignature) (locals := fun _ => .base .bool)
      (payloadRow := Common.rowEmpty) rfl (.lit (compRefl _)) (Common.subtype_refl _) ?_
    intro occurrence membership
    rcases membership with impossible | present | impossible
    · exact impossible.elim
    · exact present
    · exact impossible.elim
  · exact .var rfl (.mono (compRefl _))
  · intro locals
    refine .app (a := Comp.pure Common.model (echoSignature.output locals))
      (b := boolOutput) (ef := Common.rowEmpty) (.var rfl (.mono (compRefl _)))
      (.var rfl (.mono (compRefl _))) ?_
    exact ⟨Common.subtype_refl _, fun _ h => h.elim False.elim id⟩
  · intro _
    exact (CommonEffectUniversalArms.union_le_iff _ _ _).mpr
      ⟨Common.subtype_refl _, Common.subtype_refl _⟩
  · intro _ occurrence membership
    rcases membership with residual | empty | arm
    · exact residual.1
    · exact empty.elim
    · exact arm

-- The executable guard above checks the premise. A deferred result is not a solution.
example (deferred : defers handlesEcho = true) :
    (infer handlesEcho).alternatives = [] ∧ Declarative handlesEcho boolOutput := by
  refine ⟨?_, echoTyped⟩
  unfold defers at deferred
  cases result : infer handlesEcho <;> simp_all [Outcome.alternatives]

-- Closed input computation row syntax cannot contain an operation head.
private theorem closedRowEmpty (row : RowTerm Empty) :
    row.eval Common.model Empty.elim = Common.rowEmpty := by
  induction row with
  | var name => exact name.elim
  | empty => rfl
  | join first last firstEmpty lastEmpty =>
    change Common.rowJoin (first.eval Common.model Empty.elim)
      (last.eval Common.model Empty.elim) = Common.rowEmpty
    rw [firstEmpty, lastEmpty]
    exact Common.rowLe_antisymm
      ((Common.rowJoin_le_iff _ _ _).mpr ⟨Common.rowLe_refl _, Common.rowLe_refl _⟩)
      (Common.rowEmpty_le _)

example (term : CompTerm Empty) :
    (term.eval Common.model Empty.elim).2 = Common.rowEmpty := closedRowEmpty term.row

private def unitInput : Input 0 := ⟨[], [], .lit .unit⟩

-- A kernel-checked member exists on a positive control.
example : ∃ a ∈ (infer unitInput).alternatives,
    ∀ (rows : a.RParameters) (values : a.VParameters),
      Declarative unitInput (a.instantiate rows values) := by
  have nonempty : (infer unitInput).alternatives.isEmpty = false := by decide
  cases result : (infer unitInput).alternatives with
  | nil => simp [result] at nonempty
  | cons first rest =>
    have member : first ∈ (infer unitInput).alternatives := by simp [result]
    exact ⟨first, by simp, resolved_recursive_core_sound676 0 _ first member⟩

-- The theorem applies to each actual member with unrestricted parameters.
example (a : Alternative 1) (member : a ∈ (infer effectfulApp).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative effectfulApp (a.instantiate rows values) :=
  resolved_recursive_core_sound676 1 _ a member rows values

example (a : Alternative 1) (member : a ∈ (infer recordField).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative recordField (a.instantiate rows values) :=
  resolved_recursive_core_sound676 1 _ a member rows values

example (a : Alternative 1) (member : a ∈ (infer collidedKeys).alternatives)
    (rows : a.RParameters) (values : a.VParameters) :
    Declarative collidedKeys (a.instantiate rows values) :=
  resolved_recursive_core_sound676 1 _ a member rows values

end Yulang.I141.SupervisorAuditC676
