import Goal.SharedSourceChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CapturedRecordPriorityC711

def env : Env := ⟨[
  ⟨0,.arrow .int .bool⟩,
  ⟨0,.arrow .bool .unit⟩,
  ⟨0,.arrow (.arrow .int .bool) .unit⟩,
  ⟨0,.arrow .any .int⟩],[]⟩

def value : Expr := .record [(0,.lam (.app (.field (.var 1) 0) (.var 0)))]
def times : Expr := .record
  [(0,.app (.field (.var 0) 0) (.lit (.int 3))),
   (1,.app (.field (.var 0) 0) (.lit (.bool true)))]
def source : Expr := .lam (.letE value times)

abbrev closure : MonoTy := .arrow .any .bool
abbrev rowType : MonoTy := .record (.cons 0 closure .nil)
abbrev result : MonoTy := .record (.cons 0 .bool (.cons 1 .bool .nil))
abbrev req : Demand := PolarView.demandView rowType
abbrev outer : List Binding := .parameter req :: env.locals.map Binding.signature
abbrev inner : List Binding := .parameter .any :: outer

theorem source_is_typed : Typing env source (.arrow req result) := by
  have owner : LocalTyping [] inner (.var 1) rowType :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees rowType))
  have input : LocalTyping [] inner (.var 0) (.any : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  have captured : LocalTyping [] outer value rowType :=
    LocalTyping.record (.cons (LocalTyping.lam (LocalTyping.app (LocalTyping.field owner) input)) .nil)
  have recv : LocalTyping [] (.poly value outer::outer) (.field (.var 0) 0) closure :=
    LocalTyping.field (LocalTyping.var rfl (BindingTyping.poly captured))
  have first := LocalTyping.app recv (LocalTyping.check (LocalTyping.lit (value := .int 3))
    ((GroundCheck.accepts_iff _ _).mp rfl))
  have second := LocalTyping.app recv (LocalTyping.check (LocalTyping.lit (value := .bool true))
    ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.lam (LocalTyping.letValue rfl captured (LocalTyping.record (.cons first (.cons second .nil))))

def actual : Bool :=
  match Impl.infer env source with | .ok _ => true | .error _ => false

#guard (SharedSourceChecksC711.raw env (InlineGuard.under env.locals.length source)).any
  (fun s => LexicalWitness.preferSharedCall s && LexicalWitness.checksSharedCall s)

#guard actual

#print axioms source_is_typed
#print axioms LexicalWitness.priority_preserves_result

end Yulang.Goal.CapturedRecordPriorityC711
