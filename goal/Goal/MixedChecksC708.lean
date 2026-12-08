import Goal.AliasChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedChecksC708

open ChecksC706 ChecksC707

def capturedComputed : Expr := .letE (knownId .unit)
  (.lam (.letE (.app idExpr (.var 1)) (.var 0)))

abbrev capturedPacket : Scheme :=
  ⟨6,[.accepts .unit (.param 0),
    .subtype (.arrow (.param 3) (.param 3)) (.arrow (.param 1) (.param 2)),
    .accepts (.param 0) (.param 1)],.arrow .any (.param 2)⟩

theorem nested_computed_returns :
    Impl.infer emptyEnv capturedComputed = .ok capturedPacket := by
  unfold capturedComputed
  rw [Impl.infer_computed_let _ _ _ rfl,
    Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem nested_computed_is_original_typing :
    Typing emptyEnv capturedComputed (.arrow .any .unit) := by
  have model : capturedPacket.Instance (.arrow .any .unit) := by
    let a : Lexical.Assignment 6 := fun _ _ => .unit
    have good : Intro.Compatible a := fun _ => PolarView.demandView_guarantees (.unit : MonoTy)
    exact LexicalWitness.checked_instance capturedPacket a good rfl
  exact (Impl.implemented_returns_are_sound _ _ _ nested_computed_returns).2 _ model

def bothKinds : Expr := .lam (.letE (.app idExpr (.var 0))
  (.record [(1,.var 0),(2,.var 1)]))

abbrev bothPacket : Scheme :=
  ⟨6,[.subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1))],
    .arrow (.inter (.param 0) (.param 5)) (.record (.cons 1 (.param 1) (.cons 2 (.param 5) .nil)))⟩

theorem mixed_scope_at_actual_entry : Impl.infer emptyEnv bothKinds = .ok bothPacket := by
  rw [Impl.infer.eq_1]
  rfl

theorem original_parameter_and_computed_read_keep_their_roles :
    Typing emptyEnv bothKinds (.arrow (.inter .bool .bool) (.record (.cons 1 .bool (.cons 2 .bool .nil)))) := by
  have model : bothPacket.Instance
      (.arrow (.inter .bool .bool) (.record (.cons 1 .bool (.cons 2 .bool .nil)))) := by
    let a : Lexical.Assignment 6 := fun _ _ => .bool
    exact LexicalWitness.checked_instance bothPacket a
      (fun _ => PolarView.demandView_guarantees (.bool : MonoTy)) rfl
  exact (Impl.implemented_returns_are_sound _ _ _ mixed_scope_at_actual_entry).2 _ model

def discardedBadRhs : Expr := .lam (.letE (.app count count) (.lit .unit))
def nestedProject : Expr := .lam (.letE (.field (.record [(4,.var 0)]) 4) (.var 0))
def argumentWithTailParameter : Expr := .lam (.app (.var 1) (.letE (knownId .unit) (.var 1)))

theorem unsupported_negative_tail_is_explicit :
    MixedMono.runLexical projectionCallEnv argumentWithTailParameter = none := rfl

#guard succeeds emptyEnv capturedComputed
#guard succeeds emptyEnv bothKinds
#guard succeeds emptyEnv nestedProject
#guard succeeds emptyEnv (.lam (.letE (knownId .unit) (.letE (.app idExpr (.var 0)) (.var 0))))
#guard !succeeds emptyEnv discardedBadRhs
#guard !succeeds projectionCallEnv argumentWithTailParameter

end Yulang.Goal.MixedChecksC708
