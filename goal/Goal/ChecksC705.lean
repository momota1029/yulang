import Goal.ApplyPrincipal
import Goal.Main
import Goal.LexicalWitness

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ChecksC705

private def empty : Env := ⟨[],[]⟩
private def identity : Expr := .lam (.var 0)
private def constExpr : Expr := .lam (.lam (.var 1))
private def litInt : Expr := .lit (.int 7)
private def litBool : Expr := .lit (.bool true)

private def succeeds (env : Env) (e : Expr) : Bool :=
  match Impl.infer env e with
  | .ok _ => true
  | .error _ => false

private def rankOne : Signature := ⟨1,.arrow (.param 0) (.param 0)⟩
private def ambient : Env := ⟨[rankOne],[]⟩

#guard succeeds empty identity
#guard succeeds empty constExpr
#guard succeeds ambient (.var 0)
#guard succeeds ambient (.lam (.var 1))
#guard succeeds empty (.app identity litInt)
#guard succeeds empty (.app (.app constExpr litInt) litBool)
#guard succeeds ambient (.app (.var 0) litBool)
#guard !succeeds empty (.var 0)
#guard !succeeds empty (.app litInt litBool)

private abbrev idScheme : Scheme :=
  ⟨1,[],.arrow (.param 0) (.param 0)⟩

private abbrev appliedId : Scheme :=
  Apply.packet idScheme (Impl.literalScheme (.int 7)) (.param 0) (.param 0)

/-- The successful application retains its inferred bound: the checked return
is not specialized to the default nonemptiness witness. -/
theorem identity_application_returns_int :
    Impl.infer empty (.app identity litInt) = .ok appliedId ∧
      appliedId.Instance .int := by
  constructor
  · rfl
  · refine ⟨fun _ _ => .int, ?_, ?_, rfl⟩
    · intro i casts depth probe known
      cases depth <;> cases probe <;> exact known
    · intro bound mem
      change bound ∈ [Bound.accepts Ty.int (Ty.param 0)] at mem
      have same : bound = Bound.accepts Ty.int (Ty.param 0) := List.mem_singleton.mp mem
      subst bound
      exact Apply.checkDemand_sound _ _ rfl

/-- The checked new lexical path has a real model of the fixed self-application
example, while the current public inference entry still lacks the connection. -/
theorem self_application_gap :
    Typing empty LexicalWitness.selfApplication
      (.arrow (.inter .int (.arrow .int .bool)) .bool) ∧
    Impl.infer empty LexicalWitness.selfApplication = .error .untypable := by
  exact ⟨(LexicalWitness.run_sound empty _ _ LexicalWitness.self_application_returns).2
    _ LexicalWitness.self_application_has_finite_instance, rfl⟩

/-- This refutes completeness only of the current partial implementation;
it does not refute the fixed goal as an existence/implementation task. -/
theorem current_entry_is_not_complete : ¬ Complete Impl.infer := by
  intro complete
  obtain ⟨scheme, hit⟩ := complete empty LexicalWitness.selfApplication _
    self_application_gap.1
  rw [self_application_gap.2] at hit
  contradiction

end Yulang.Goal.ChecksC705
