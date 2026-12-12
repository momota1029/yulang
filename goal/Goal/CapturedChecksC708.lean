import Goal.ChecksC705
import Goal.FloatChecksC708

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CapturedChecksC708

open scoped ChecksC705
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open ChecksC706 ChecksC707

def capturedPair : Expr := .lam (.letE (.lam (.var 1)) (.record
  [(1,.app (.var 0) count),(2,.app (.var 0) yes),(3,.var 1)]))

def capturedAfterLambda : Expr := .lam (.letE (.lam (.var 1)) (.lam (.record
  [(1,.app (.var 1) count),(2,.var 0),(3,.var 2)])))

abbrev pairPacket : Scheme :=
  ⟨8,[.subtype (.arrow .any (.param 2)) (.arrow (.param 0) (.param 1)),
    .accepts .int (.param 0),
    .subtype (.arrow .any (.param 5)) (.arrow (.param 3) (.param 4)),
    .accepts .bool (.param 3)],
    .arrow (.inter (.param 2) (.inter (.param 5) (.param 6)))
      (.record (.cons 1 (.param 1) (.cons 2 (.param 4) (.cons 3 (.param 6) .nil))))⟩

theorem captured_value_used_twice_at_entry : Impl.infer emptyEnv capturedPair = .ok pairPacket := by
  decide +kernel

private def chosen (p : Polarity) (i : Fin 8) : Ty Empty p :=
  if i.val=0 ∨ i.val=3 then .any else .unit

private theorem coherent : Intro.Compatible chosen := by
  intro i c k q seen
  by_cases which : i.val=0 ∨ i.val=3
  · simp only [chosen,ite_eq_left which] at seen ⊢
    exact Intro.anyCompatible i c k q seen
  · simp only [chosen,ite_eq_right which] at seen ⊢
    exact PolarView.demandView_guarantees (.unit : MonoTy) c k q seen

theorem independent_applications_retain_the_same_capture :
    Typing emptyEnv capturedPair
      (.arrow (.inter .unit (.inter .unit .unit)) (.record (.cons 1 .unit (.cons 2 .unit (.cons 3 .unit .nil))))) := by
  apply (Impl.implemented_returns_are_sound _ _ _ captured_value_used_twice_at_entry).2
  exact LexicalWitness.checked_instance pairPacket chosen coherent rfl

#guard succeeds emptyEnv ChecksC705.innerCapturedValue
#guard succeeds emptyEnv capturedPair
#guard succeeds emptyEnv capturedAfterLambda
#guard succeeds emptyEnv (.lam (.letE (.lam (.lam (.var 2))) (.app (.app (.var 0) count) yes)))
#guard !succeeds emptyEnv (.lam (.letE (.lam (.var 3)) (.lit .unit)))
#guard succeeds emptyEnv ChecksC705.innerCapturingApplication

end Yulang.Goal.CapturedChecksC708
