import Goal.GraphValueChecksC712
import Goal.JoinedCallableChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RigidJoinChecksC712

def f : Signature := ⟨0,.arrow .int .bool⟩
def g : Signature := ⟨0,.arrow .int .unit⟩
def env : Env := ⟨[f,g],[]⟩
abbrev outside : List Binding := .parameter .any::env.locals.map Binding.signature
abbrev inside : List Binding := .parameter .int::outside

def callback (index : Nat) : Expr := .lam (.app (.var index) (.var 0))
def input (swap : Bool) : Expr :=
  .caseE (.lit .unit) [(.wildcard,callback (if swap then 3 else 2)),(.wildcard,callback (if swap then 2 else 3))]
def copied (swap : Bool) : Expr := .app (.lam (.var 0)) (input swap)
def body (last : Literal) : Expr :=
  .record [(0,.app (.var 0) (.lit (.int 3))),(1,.app (.var 0) (.lit last))]
def term (swap : Bool) (last : Literal) : Expr := .lam (.letE (copied swap) (body last))

private theorem bound_int : LocalTyping [] inside (.var 0) (.int : Demand) :=
  LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))

private theorem left_typed : LocalTyping [] outside (callback 2) (.arrow .int .any : MonoTy) := by
  have fro : LocalTyping [] inside (.var 2) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.subsume (LocalTyping.app fro bound_int)
    (SubtypeWitness.check_sound _ _ rfl))

private theorem right_typed : LocalTyping [] outside (callback 3) (.arrow .int .any : MonoTy) := by
  have fro : LocalTyping [] inside (.var 3) (.arrow .int .unit : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  exact LocalTyping.lam (LocalTyping.subsume (LocalTyping.app fro bound_int)
    (SubtypeWitness.check_sound _ _ rfl))

abbrev commonType : MonoTy := .arrow .int .any
abbrev commonNeed : Demand := .arrow .int .any

private theorem input_typed (swap : Bool) :
    LocalTyping [] outside (input swap) commonType := by
  cases swap
  · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,callback 2),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl left_typed (ArmsTyping.cons (locals := []) rfl right_typed ArmsTyping.nil))
  · exact LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,callback 3),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl right_typed (ArmsTyping.cons (locals := []) rfl left_typed ArmsTyping.nil))

theorem typed_two_rigid_calls (swap : Bool) (last : Int) :
    Typing env (term swap (.int last)) (.arrow .any (.record (.cons 0 .any (.cons 1 .any .nil)))) := by
  apply LocalTyping.lam
  have self : LocalTyping [] outside (.lam (.var 0))
      (Ty.arrow (p := .producer) commonNeed commonType) := by
    apply LocalTyping.lam
    exact LocalTyping.var rfl (BindingTyping.parameter (PolarView.demandView_guarantees commonType))
  have transported : LocalTyping [] outside (copied swap) commonType :=
    LocalTyping.app self (LocalTyping.check (input_typed swap) ((GroundCheck.accepts_iff _ _).mp rfl))
  have read : LocalTyping [] (.mono commonType::outside) (.var 0) commonType :=
    LocalTyping.var rfl BindingTyping.mono
  have get (i : Int) : LocalTyping [] (.mono commonType::outside) (.app (.var 0) (.lit (.int i))) (.any : MonoTy) :=
    LocalTyping.app read (LocalTyping.check (LocalTyping.lit (value := .int i)) ((GroundCheck.accepts_iff _ _).mp rfl))
  exact LocalTyping.letMono transported (LocalTyping.record (.cons (get 3) (.cons (get last) .nil)))

def raw (swap : Bool) (v : Literal) :=
  SharedSourceChecksC711.raw env (term swap v)

def defaultModel (s : Scheme) : Bool :=
  LexicalWitness.verifies s (JoinCallableProposal.propose s (LexicalWitness.sourceOrderProposal s))

#guard (raw false (.int 5)).any (fun s => s.parameters == 17 && s.bounds.length == 8 &&
  !defaultModel s && LexicalWitness.checksJoinedCallable s)
#guard (raw true (.int 5)).any LexicalWitness.checksJoinedCallable
#guard !(raw false (.bool true)).any LexicalWitness.checksJoinedCallable
#guard match Impl.infer env (term false (.int 5)) with | .ok _ => true | .error _ => false
#guard match Impl.infer env (term true (.int 5)) with | .ok _ => true | .error _ => false

#print axioms typed_two_rigid_calls
#print axioms LexicalWitness.joined_callable_instance

end Yulang.Goal.RigidJoinChecksC712
