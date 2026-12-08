import Goal.RelayDiagnosticC707

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AliasChecksC708

open ChecksC706 ChecksC707

def computedAlias : Expr := .letE (knownId .unit) (.lam (.letE (.var 1) (.var 0)))
def lambdaAlias : Expr := .lam (.letE (.var 0) (.var 0))
def aliasPair : Expr := .letE LexicalWitness.selfApplication
  (.letE (.var 0) (.record [(4,.var 0),(5,.var 0)]))

theorem keeps_each_physical_binder :
    AliasScope.normalize 1 (.lam (.letE (.var 1) (.lam (.record
      [(4,.var 1),(5,.var 0),(6,.var 2),(7,.var 3)])))) =
    some (.lam (.lam (.record [(4,.var 2),(5,.var 0),(6,.var 1),(7,.var 2)]))) := rfl

theorem formerly_rejected_alias_returns :
    Impl.infer emptyEnv computedAlias = .ok capturedScheme := by
  unfold computedAlias
  rw [Impl.infer_computed_let _ _ _ rfl,
    Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem alias_has_unit_result : Typing emptyEnv computedAlias (.arrow .any .unit) :=
  (Impl.implemented_returns_are_sound _ _ _ formerly_rejected_alias_returns).2 _
    capture_has_unit_codomain

theorem bounded_alias_returns_original_pair :
    Impl.infer emptyEnv aliasPair = .ok ChecksC707.polyPair.scheme := by
  unfold aliasPair
  rw [Impl.infer_value_let _ _ _ rfl,
    Impl.keepBase emptyEnv LexicalWitness.selfApplication LexicalWitness.selfScheme rfl]
  rfl

theorem alias_uses_remain_independent :
    Typing emptyEnv aliasPair (.record
      (.cons 4 (.arrow (.inter .int (.arrow .int .bool)) .bool)
      (.cons 5 (.arrow (.inter .bool (.arrow .bool .unit)) .unit) .nil))) :=
  (Impl.implemented_returns_are_sound _ _ _ bounded_alias_returns_original_pair).2 _
    separately_instantiated_bounded_reads

theorem out_of_scope_alias_cannot_disappear :
    AliasScope.normalize 0 (.lam (.letE (.var 1) (.lit .unit))) = none := rfl

#guard succeeds emptyEnv computedAlias
#guard succeeds emptyEnv lambdaAlias
#guard succeeds emptyEnv aliasPair
#guard !succeeds emptyEnv (.lam (.letE (.var 1) (.lit .unit)))
#guard !succeeds emptyEnv (.letE (knownId .unit) (.lam (.letE (.var 2) (.lit .unit))))
#guard succeeds projectionCallEnv (.lam (.letE (.var 0) (.app (.var 2) (.var 0))))
#guard !succeeds emptyEnv (.lam (.letE (.var 0) (.app count (.var 0))))

end Yulang.Goal.AliasChecksC708
