import Goal.GraphClosedCallChecksC712

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphRelayChecksC712

open GraphClosedCallChecksC712 (env casesArg)

def relay : Nat → Nat → Expr
  | 0,i => .var i
  | n+1,i => .lam (.app (relay n (i+1)) (.var 0))

def program (n : Nat) (v : Literal) : Expr :=
  .lam (.app (relay n 1) (casesArg v))

abbrev sig := CaseArgumentChecksC711.acceptsInt

theorem every_relay_typed (n i : Nat) (context : List Binding)
    (ground : context[i]? = some (.signature sig)) :
    LocalTyping [] context (relay n i) (.arrow .int .bool : MonoTy) := by
  induction n generalizing i context with
  | zero => exact LocalTyping.var ground (BindingTyping.signature (ComputedLet.signature_instance _))
  | succ n ih =>
    have moved : (.parameter (.int : Demand)::context)[i+1]? = some (.signature sig) := ground
    have fn := ih (i+1) (.parameter .int::context) moved
    have src : LocalTyping [] (.parameter .int::context) (.var 0) (.int : Demand) :=
      LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
    exact LocalTyping.lam (LocalTyping.app fn src)

theorem every_relay_program_typed (n : Nat) (v : Int) :
    Typing env (program n (.int v)) (.arrow .any .bool) := by
  let ctx : List Binding := .parameter .any::env.locals.map Binding.signature
  have head := every_relay_typed n 1 ctx rfl
  have arg : LocalTyping [] ctx (casesArg (.int v)) (.int : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.lit (.int 7)),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int 7))
        (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int v)) ArmsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app head (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

def raw (n : Nat) (v : Literal) := SharedSourceChecksC711.raw env (program n v)

def rawAnswer (n : Nat) (v : Literal) (answer : Bool) : Bool :=
  (raw n v).any (fun s => (LexicalWitness.exactGraph s).isNone &&
    GraphNormalize.decision s == some answer)

def succeeds (n : Nat) (v : Literal) : Bool :=
  match Impl.infer env (program n v) with | .ok _ => true | .error _ => false

#guard [0,1,3,7,12,14].all (fun n => rawAnswer n (.int 10) true)
#guard [0,1,3,7,12,14].all (fun n => rawAnswer n (.bool true) false)
#guard succeeds 1 (.int 10)
#guard succeeds 7 (.int 10)
#guard succeeds 14 (.int 10)
#guard !succeeds 7 (.bool true)

#guard (raw 1 (.int 10)).any (fun s =>
  (GraphNormalize.view s).any (fun residual =>
    (GraphNormalize.saturate 1 residual).any (fun r => (FiniteGraphPacket.check r).isNone)))

#eval [1,3,7,12,14].map (fun n =>
  (n,(raw n (.int 10)).map (fun s =>
    (s.parameters,s.bounds.length,(GraphNormalize.working s).map (·.bounds.length),
      GraphNormalize.decision s))))

#print axioms every_relay_typed
#print axioms every_relay_program_typed
#print axioms GraphNormalize.saturate_exact

end Yulang.Goal.GraphRelayChecksC712
