import Goal.ChecksC706

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ChecksC707

open ChecksC706

def idExpr : Expr := .lam (.var 0)
abbrev idScheme : Scheme := ⟨1,[],.arrow (.param 0) (.param 0)⟩
abbrev idApplied (l : Literal) : Scheme :=
  Apply.packet idScheme (Impl.literalScheme l) (.param 0) (.param 0)
def knownId (l : Literal) : Expr := .app idExpr (.lit l)
def readUnit : Expr := .letE (knownId .unit) (.var 0)
def readPair : Expr := .letE (knownId (.bool true)) (.record [(4,.var 0),(5,.var 0)])
def readArm : Expr := .caseE (knownId (.int 4)) [(.bind,.var 0)]
def appliedRead : Expr := .letE (knownId (.bool true)) (.app (.var 1) (.var 0))

#guard succeeds emptyEnv readUnit
#guard succeeds emptyEnv readPair
#guard succeeds emptyEnv readArm
#guard succeeds projectionCallEnv appliedRead
#guard !succeeds projectionCallEnv (.letE (knownId .unit) (.app (.var 1) (.var 0)))
#guard !succeeds emptyEnv (.letE (knownId .unit) (.var 1))
#guard succeeds emptyEnv (.field readPair 4)

abbrev unitResult : Scheme := ⟨2,[.accepts .unit (.param 0)],.param 0⟩
abbrev pairResult : Scheme := ⟨3,[.accepts .bool (.param 0)],
  .record (.cons 4 (.param 0) (.cons 5 (.param 0) .nil))⟩

theorem former_gap_now_returns :
    Impl.infer emptyEnv readUnit = .ok unitResult := by
  unfold readUnit
  rw [Impl.infer_computed_let _ _ _ rfl,Impl.keepBase emptyEnv (knownId .unit) (idApplied .unit) rfl]
  rfl

theorem pair_uses_one_slot :
    Impl.infer emptyEnv readPair = .ok pairResult := by
  unfold readPair
  rw [Impl.infer_computed_let _ _ _ rfl,
    Impl.keepBase emptyEnv (knownId (.bool true)) (idApplied (.bool true)) rfl]
  rfl

theorem all_pair_instances_share_the_same_type (t : MonoTy)
    (instanceAt : pairResult.Instance t) :
    ∃ v, t = .record (.cons 4 v (.cons 5 v .nil)) := by
  obtain ⟨model,_,_,rfl⟩ := instanceAt
  exact ⟨model .producer 0,rfl⟩

theorem old_result_has_unit : unitResult.Instance .unit := by
  refine ⟨fun _ _ => .unit,?_,?_,rfl⟩
  · intro i casts n q has
    exact PolarView.demandView_guarantees (.unit : MonoTy) casts n q has
  · intro b mem
    change b ∈ [Bound.accepts .unit (.param 0)] at mem
    have exactBound := List.mem_singleton.mp mem
    subst b
    exact (GroundCheck.accepts_iff _ _).mp rfl

end Yulang.Goal.ChecksC707

