import Goal.GraphRuntimeC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphStructuralChecksC712

def env : Env := ⟨[],[]⟩

def armRecord (label : Nat) : Expr :=
  .record [(label,.var 0),(label,.lit (.bool true))]
def recordJoin (lhs rhs : Nat) : Expr :=
  .caseE (.lit .unit) [(.wildcard,armRecord lhs),(.wildcard,armRecord rhs)]
def projected (lhs rhs : Nat) : Expr := .lam (.field (recordJoin lhs rhs) 0)

def constantApplication : Expr := .lam (.app (.lam (.var 1)) (.var 0))

abbrev recordType : RecordTy Empty .producer := .cons 0 .int (.cons 0 .bool .nil)

theorem heterogeneous_duplicate_record_source_typed :
    Typing env (projected 0 0) (.arrow .int .int) := by
  apply LocalTyping.lam
  have use : LocalTyping [] [.parameter .int] (.var 0) (.int : MonoTy) := by
    exact LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have each : LocalTyping [] [.parameter .int] (armRecord 0) (.record recordType) :=
    LocalTyping.record (.cons use (.cons (LocalTyping.lit (value := .bool true)) .nil))
  have joined : LocalTyping [] [.parameter .int] (recordJoin 0 0) (.record recordType) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,armRecord 0),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl each (ArmsTyping.cons (locals := []) rfl each ArmsTyping.nil))
  exact LocalTyping.field (LocalTyping.subsume joined (RecordOrder.singletonProjection recordType 0 .int rfl))

theorem constant_call_is_typed : Typing env constantApplication (.arrow .int .int) := by
  apply LocalTyping.lam
  have body : LocalTyping [] [.parameter .any,.parameter .int] (.var 1) (.int : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees (.int : MonoTy)))
  have head := LocalTyping.lam body
  have actual : LocalTyping [] [.parameter .int] (.var 0) (.any : Demand) := by
    apply LocalTyping.var (binding := .parameter .int) rfl
    apply BindingTyping.parameter
    intro casts k obs proved
    cases k <;> cases obs <;> first | contradiction | exact CastExtension.triv _ _ _
  exact LocalTyping.app head actual

def accepts (expression : Expr) : Bool :=
  match Impl.infer env expression with | .ok _ => true | .error _ => false

def normalizedAnswer (expression : Expr) (verdict : Bool) : Bool :=
  (SharedSourceChecksC711.raw env expression).any (fun s =>
    (LexicalWitness.exactGraph s).isNone && GraphNormalize.decision s == some verdict)

#guard normalizedAnswer (projected 0 0) true
#guard normalizedAnswer (projected 0 1) false
#guard normalizedAnswer constantApplication true
#guard accepts (projected 0 0)
#guard accepts constantApplication
#guard !accepts (projected 0 1)

def rowControl : Scheme := ⟨2,
  [.subtype (.record (.cons 0 (.param 0) (.cons 0 .bool (.cons 1 .unit .nil))))
    (.record (.cons 0 (.param 1) (.cons 0 .bool (.cons 1 .unit .nil)))),
   .subtype .int (.param 0), .subtype (.param 1) .int],
   .param 1⟩
#guard GraphNormalize.decision rowControl == some true
#guard (GraphNormalize.view rowControl).any (fun s => s.bounds.length = 4)
#guard GraphNormalize.decision
    ⟨2,.subtype (.param 1) .bool :: rowControl.bounds,(.param 1 : Ty (Fin 2) .producer)⟩ == some false

#eval [projected 0 0,projected 0 1,constantApplication].map (fun e =>
  (SharedSourceChecksC711.raw env e).map (fun s =>
    (s.parameters,s.bounds.length,(GraphNormalize.view s).map (fun r => r.bounds.length),
      GraphNormalize.decision s)))

#print axioms heterogeneous_duplicate_record_source_typed
#print axioms constant_call_is_typed

end Yulang.Goal.GraphStructuralChecksC712
