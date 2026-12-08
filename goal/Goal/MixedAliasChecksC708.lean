import Goal.ClosedValueChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.MixedAliasChecksC708

open ChecksC706 ChecksC707 MixedChecksC708 ClosedValueChecksC708

def aliasInComputed : Expr := .lam (.letE (.app idExpr (.var 0))
  (.letE (.var 0) (.record [(1,.var 0),(2,.var 2)])))

def aliasBeforeComputed : Expr := .letE (knownId .unit)
  (.lam (.letE (.var 1) (.letE (.app idExpr (.var 0)) (.var 0))))

def aliasOfClosedPoly : Expr := .lam (.letE idExpr
  (.letE (.var 0) (.record [(1,.app (.var 0) count),(2,.app (.var 0) yes)])))

def wouldAlterRestriction : Expr :=
  .letE (.letE (.var 0) (.lam (.var 1))) (.var 0)

theorem retained_rhs_does_not_change_value_class :
    AliasScope.normalize 1 wouldAlterRestriction = none := rfl

theorem original_mixed_cannot_erase_the_alias :
    MixedMono.runLexical emptyEnv aliasInComputed = none := rfl

theorem combined_normalization_keeps_real_computation :
    AliasScope.normalize 0 aliasInComputed = some bothKinds := rfl

theorem actual_entry_has_same_packet_after_alias_in_computation :
    Impl.infer emptyEnv aliasInComputed = .ok bothPacket := by
  rw [Impl.infer.eq_1]
  rfl

theorem capture_still_reaches_inner_rhs :
    Impl.infer emptyEnv aliasBeforeComputed = .ok capturedPacket := by
  unfold aliasBeforeComputed
  rw [Impl.infer_computed_let _ _ _ rfl,
    Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem alias_of_local_poly_keeps_both_instantiations :
    Impl.infer emptyEnv aliasOfClosedPoly = .ok twoPacket := by
  rw [Impl.infer.eq_1]
  rfl

#guard succeeds emptyEnv aliasInComputed
#guard succeeds emptyEnv aliasBeforeComputed
#guard succeeds emptyEnv aliasOfClosedPoly

end Yulang.Goal.MixedAliasChecksC708
