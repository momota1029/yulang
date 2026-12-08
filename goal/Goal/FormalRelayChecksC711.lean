import Goal.CaseArgumentChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FormalRelayChecksC711

open CaseArgumentChecksC711 (acceptsInt intRow intReq field0)

def env : Env := ⟨[acceptsInt],[]⟩
abbrev fnTy : MonoTy := .arrow .int .bool
abbrev fnReq : Demand := PolarView.demandView fnTy
abbrev ambient : List Binding := env.locals.map Binding.signature
abbrev outer : List Binding := .parameter intReq :: ambient
abbrev inner : List Binding := .parameter fnReq :: outer

def source : Expr :=
  .lam (.app (.lam (.app (.var 0) (field0 (.var 1)))) (.var 1))

theorem original_source_typing : Typing env source (.arrow intReq .bool) := by
  have callable : LocalTyping [] inner (.var 0) fnTy :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fnTy))
  have row : LocalTyping [] inner (.var 1) intRow :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees intRow))
  have payload : LocalTyping [] inner (field0 (.var 1)) (.int : Demand) :=
    LocalTyping.check (LocalTyping.field row) ((GroundCheck.accepts_iff _ _).mp rfl)
  have input : LocalTyping [] outer (.var 1) fnTy :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.app (LocalTyping.lam (LocalTyping.app callable payload))
    (LocalTyping.check input ((GroundCheck.accepts_iff _ _).mp rfl)))

def returned (e : Expr) : Bool :=
  match Impl.infer env e with | .ok _ => true | .error _ => false

#guard returned source

def invalid : Expr := .lam (.app (.lam (.app (.var 0) (field0 (.var 1)))) (.lit (.bool false)))
#guard !returned invalid

#guard (SharedSourceChecksC711.raw env source).any LexicalWitness.checksFormal

def viaIdentity : Expr :=
  .lam (.app (.app (.lam (.var 0)) (.lam (.app (field0 (.var 1)) (.var 0))))
    (.lit (.int 3)))

abbrev callbackRow : MonoTy := .record (.cons 0 fnTy .nil)
abbrev callbackRowReq : Demand := PolarView.demandView callbackRow
abbrev callbackOuter : List Binding := .parameter callbackRowReq :: ambient
abbrev callbackInner : List Binding := .parameter .int :: callbackOuter

theorem identity_source_typing : Typing env viaIdentity (.arrow callbackRowReq .bool) := by
  have row : LocalTyping [] callbackInner (.var 1) callbackRow :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees callbackRow))
  have demanded : LocalTyping [] callbackInner (.var 0) (.int : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  have callback : LocalTyping [] callbackOuter
      (.lam (.app (field0 (.var 1)) (.var 0))) fnTy :=
    LocalTyping.lam (LocalTyping.app (LocalTyping.field row) demanded)
  have idBody : LocalTyping [] (.parameter fnReq::callbackOuter) (.var 0) fnTy :=
    LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees fnTy))
  have applied : LocalTyping [] callbackOuter
      (.app (.lam (.var 0)) (.lam (.app (field0 (.var 1)) (.var 0)))) fnTy :=
    LocalTyping.app (LocalTyping.lam idBody)
      (LocalTyping.check callback ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.lam (LocalTyping.app applied (LocalTyping.check
    (LocalTyping.lit (value := .int 3)) ((GroundCheck.accepts_iff _ _).mp rfl)))

#guard returned viaIdentity

#print axioms original_source_typing
#print axioms identity_source_typing

end Yulang.Goal.FormalRelayChecksC711
