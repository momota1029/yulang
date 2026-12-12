import Goal.ChecksC705
import Goal.MixedChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ClosedValueChecksC708

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open ChecksC706 ChecksC707

def twoReads : Expr :=
  .lam (.letE idExpr (.record [(1,.app (.var 0) count),(2,.app (.var 0) yes)]))

def shadow : Expr :=
  .letE (knownId .unit)
    (.lam (.letE idExpr (.record [(1,.app (.var 0) count),(2,.app (.var 0) yes),(3,.var 2)])))

abbrev twoPacket : Scheme := ⟨7,[
  .subtype (.arrow (.param 2) (.param 2)) (.arrow (.param 0) (.param 1)),
  .accepts .int (.param 0),
  .subtype (.arrow (.param 5) (.param 5)) (.arrow (.param 3) (.param 4)),
  .accepts .bool (.param 3)],
  .arrow .any (.record (.cons 1 (.param 1) (.cons 2 (.param 4) .nil)))⟩

theorem lexical_closed_identity_has_encoded_signature :
    ClosedValues.encode emptyEnv idExpr = some ⟨1,.arrow (.param 0) (.param 0)⟩ := rfl

theorem two_reads_return_actual_packet : Impl.infer emptyEnv twoReads = .ok twoPacket := by
  decide +kernel

private def typeAt (p : Polarity) (i : Fin 7) : Ty Empty p :=
  if i.val<3 then .int else .bool

private theorem compatible : Intro.Compatible typeAt := by
  intro i c k q seen
  by_cases h : i.val<3
  · simp [typeAt,h] at seen ⊢
    exact PolarView.demandView_guarantees (.int : MonoTy) c k q seen
  · simp [typeAt,h] at seen ⊢
    exact PolarView.demandView_guarantees (.bool : MonoTy) c k q seen

theorem independent_int_bool_inside_lambda :
    Typing emptyEnv twoReads (.arrow .any (.record (.cons 1 .int (.cons 2 .bool .nil)))) := by
  have witness : twoPacket.Instance (.arrow .any (.record (.cons 1 .int (.cons 2 .bool .nil)))) :=
    LexicalWitness.checked_instance twoPacket typeAt compatible rfl
  exact (Impl.implemented_returns_are_sound _ _ _ two_reads_return_actual_packet).2 _ witness

theorem open_lambda_is_not_promoted :
    ClosedValues.encode emptyEnv (.lam (.var 1)) = none := rfl

#guard succeeds emptyEnv ChecksC705.innerValue
#guard succeeds emptyEnv twoReads
#guard succeeds emptyEnv shadow
#guard succeeds emptyEnv (.lam (.letE idExpr (.letE (.app (.var 0) count) (.var 0))))
#guard !succeeds emptyEnv (.lam (.letE (.lam (.var 3)) (.lit .unit)))
#guard succeeds emptyEnv ChecksC705.innerCapturingApplication

end Yulang.Goal.ClosedValueChecksC708
