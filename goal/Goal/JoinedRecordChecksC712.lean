import Goal.RigidJoinChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinedRecordChecksC712

abbrev env := CaseArgumentChecksC711.env
abbrev outside : List Binding := .parameter .any::env.locals.map Binding.signature
abbrev row : RecordTy Empty .producer := .cons 0 (.arrow .int .bool) (.cons 1 .int .nil)
abbrev value : MonoTy := .record row
abbrev request : Demand := PolarView.demandView value

def fRecord (v : Literal) : Expr := .record [(0,.var 1),(1,.lit v)]
def formed (v : Literal) : Expr :=
  .caseE (.lit .unit) [(.wildcard,fRecord (.int 7)),(.wildcard,fRecord v)]
def chosen (v : Literal) : Expr := .app (.lam (.var 0)) (formed v)
def body : Expr := .app (.field (.var 0) 0) (.field (.var 0) 1)
def term (v : Literal) : Expr := .lam (.letE (chosen v) body)

private theorem typed_arm (i : Int) : LocalTyping [] outside (fRecord (.int i)) value := by
  have cb : LocalTyping [] outside (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.record (.cons cb (.cons (LocalTyping.lit (value := .int i)) .nil))

theorem actual_source_typed (i : Int) : Typing env (term (.int i)) (.arrow .any .bool) := by
  apply LocalTyping.lam
  have joined : LocalTyping [] outside (formed (.int i)) value :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,fRecord (.int 7)),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (typed_arm 7)
        (ArmsTyping.cons (locals := []) rfl (typed_arm i) ArmsTyping.nil))
  have ident : LocalTyping [] outside (.lam (.var 0)) (Ty.arrow (p := .producer) request value) :=
    LocalTyping.lam (LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees value)))
  have got : LocalTyping [] outside (chosen (.int i)) value :=
    LocalTyping.app ident (LocalTyping.check joined ((GroundCheck.accepts_iff _ _).mp rfl))
  have read : LocalTyping [] (.mono value::outside) (.var 0) value :=
    LocalTyping.var rfl BindingTyping.mono
  have f : LocalTyping [] (.mono value::outside) (.field (.var 0) 0) (.arrow .int .bool : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume read (RecordOrder.singletonProjection row 0 (.arrow .int .bool) rfl))
  have arg : LocalTyping [] (.mono value::outside) (.field (.var 0) 1) (.int : MonoTy) :=
    LocalTyping.field (LocalTyping.subsume read (RecordOrder.singletonProjection row 1 .int rfl))
  exact LocalTyping.letMono got (LocalTyping.app f
    (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

def raw (v : Literal) := SharedSourceChecksC711.raw env (term v)
#guard (raw (.int 3)).any (fun s => s.parameters == 11 && s.bounds.length == 6 &&
  !LexicalWitness.checksJoinedCallable s && LexicalWitness.checksJoinedRecord s)
#guard !(raw (.bool true)).any LexicalWitness.checksJoinedRecord
#guard match Impl.infer env (term (.int 3)) with | .ok _ => true | .error _ => false

#print axioms actual_source_typed
#print axioms LexicalWitness.joined_record_instance

end Yulang.Goal.JoinedRecordChecksC712
