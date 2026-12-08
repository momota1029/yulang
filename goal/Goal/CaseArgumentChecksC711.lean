import Goal.SharedSourceChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.CaseArgumentChecksC711

def acceptsInt : Signature := ⟨0,.arrow .int .bool⟩
def env : Env := ⟨[acceptsInt],[]⟩
def u : Expr := .lit .unit
def identity : Expr := .lam (.var 0)
def computesUnit : Expr := .app identity u
def asCase (e : Expr) : Expr := .caseE u [(.wildcard,e)]
def field0 (e : Expr) : Expr := .field e 0

inductive Layout where
  | wrappedSource | wrappedField | caseThenLet | letThenCase

def argument : Layout → Expr
  | .wrappedSource => field0 (asCase (.var 0))
  | .wrappedField => asCase (field0 (.var 0))
  | .caseThenLet => field0 (asCase (.letE computesUnit (.var 1)))
  | .letThenCase => field0 (.letE computesUnit (asCase (.var 1)))

def call (layout : Layout) : Expr := .lam (.app (.var 1) (argument layout))

abbrev intRow : MonoTy := .record (.cons 0 .int .nil)
abbrev intReq : Demand := .record (.cons 0 .int .nil)
abbrev base : List Binding := .parameter intReq :: env.locals.map Binding.signature

private theorem wrap_typed {ctx : List Binding} {e : Expr} {out : MonoTy}
    (valid : LocalTyping [] ctx e out) : LocalTyping [] ctx (asCase e) out :=
  LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
    (.inl ⟨(.wildcard,e),List.mem_cons_self,rfl⟩)
    (ArmsTyping.cons (locals := []) rfl valid ArmsTyping.nil)

private theorem produces_unit (ctx : List Binding) : LocalTyping [] ctx computesUnit (.unit : MonoTy) := by
  have readable : BindingTyping [] (.parameter .unit) (.unit : MonoTy) :=
    BindingTyping.parameter (PolarView.demandView_guarantees (.unit : MonoTy))
  exact LocalTyping.app (input := .unit) (LocalTyping.lam (LocalTyping.var rfl readable))
    (LocalTyping.check (LocalTyping.lit (value := .unit))
      ((GroundCheck.accepts_iff _ _).mp rfl))

private theorem record_binding : BindingTyping [] (.parameter intReq) intRow :=
  BindingTyping.parameter (PolarView.demandView_guarantees intRow)

theorem argument_typed (layout : Layout) : LocalTyping [] base (argument layout) (.int : MonoTy) := by
  have a : LocalTyping [] base (.var 0) intRow := LocalTyping.var rfl record_binding
  have b : LocalTyping [] (.mono .unit::base) (.var 1) intRow :=
    LocalTyping.var rfl record_binding
  cases layout
  · exact LocalTyping.field (wrap_typed a)
  · exact wrap_typed (LocalTyping.field a)
  · exact LocalTyping.field (wrap_typed (LocalTyping.letMono (produces_unit _) b))
  · exact LocalTyping.field (LocalTyping.letMono (produces_unit _) (wrap_typed b))

theorem original_call_is_typed (layout : Layout) : Typing env (call layout) (.arrow intReq .bool) := by
  have fn : LocalTyping [] base (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.app fn (LocalTyping.check (argument_typed layout)
    ((GroundCheck.accepts_iff _ _).mp rfl)))

def succeeds (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

#guard succeeds (call .wrappedSource)
#guard succeeds (call .wrappedField)
#guard succeeds (call .caseThenLet)
#guard succeeds (call .letThenCase)

-- The source-emitted packet itself passes the new check; the runtime
-- examples above are not successes of an unrelated replacement term.
#guard (SharedSourceChecksC711.raw env (call .wrappedSource)).any LexicalWitness.checksSharedCall
#guard (SharedSourceChecksC711.raw env (call .wrappedField)).any LexicalWitness.checksSharedCall
#guard (SharedSourceChecksC711.raw env (call .caseThenLet)).any LexicalWitness.checksSharedCall
#guard (SharedSourceChecksC711.raw env (call .letThenCase)).any LexicalWitness.checksSharedCall

def wrongField : Expr := .lam (.app (.var 1)
  (field0 (asCase (.record [(0,.lit (.bool true))]))))

#guard !succeeds wrongField

theorem emitted_call_has_shared_witness (s : Scheme)
    (ready : LexicalWitness.checksSharedCall s = true) : ∃ t, s.Instance t :=
  LexicalWitness.sharedCall_instance s ready

#print axioms original_call_is_typed
#print axioms emitted_call_has_shared_witness

end Yulang.Goal.CaseArgumentChecksC711
