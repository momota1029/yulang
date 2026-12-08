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

/-- Regression at the real entry, not only at the graph or witness evaluator. -/
theorem self_application_at_entry :
    Impl.infer empty LexicalWitness.selfApplication = .ok LexicalWitness.selfScheme ∧
      LexicalWitness.selfScheme.Instance (.arrow (.inter .int (.arrow .int .bool)) .bool) :=
  ⟨rfl,LexicalWitness.self_application_has_finite_instance⟩

/-- Existing declarative record typing is still outside the implemented
entry. The following is an obstruction only for this partial implementation. -/
theorem record_gap :
    Typing empty (.record []) (Ty.record .nil) ∧
      Impl.infer empty (.record []) = .error .untypable :=
  ⟨LocalTyping.record FieldsTyping.nil,rfl⟩

theorem current_entry_is_not_complete : ¬ Complete Impl.infer := by
  intro complete
  obtain ⟨scheme, hit⟩ := complete empty (.record []) _ record_gap.1
  rw [record_gap.2] at hit
  contradiction

end Yulang.Goal.ChecksC705
