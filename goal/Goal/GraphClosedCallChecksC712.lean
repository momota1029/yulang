import Goal.GraphFreeDemandChecksC712
import Goal.CaseArgumentChecksC711

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphClosedCallChecksC712

open GraphRuntimeC712 (normalized_search_complete)

abbrev env := CaseArgumentChecksC711.env
def casesArg (last : Literal) : Expr :=
  .caseE (.lit .unit) [(.wildcard,.lit (.int 7)),(.wildcard,.lit last)]
def call (last : Literal) : Expr := .lam (.app (.var 1) (casesArg last))

theorem closed_call_source_typed (n : Int) : Typing env (call (.int n)) (.arrow .any .bool) := by
  let ctx : List Binding := .parameter .any::env.locals.map Binding.signature
  have f : LocalTyping [] ctx (.var 1) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have arg : LocalTyping [] ctx (casesArg (.int n)) (.int : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.lit (.int 7)),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int 7))
        (ArmsTyping.cons (locals := []) rfl (LocalTyping.lit (value := .int n)) ArmsTyping.nil))
  exact LocalTyping.lam (LocalTyping.app f (LocalTyping.check arg ((GroundCheck.accepts_iff _ _).mp rfl)))

def raw (v : Literal) := SharedSourceChecksC711.raw env (call v)
def succeeds (v : Literal) : Bool :=
  match Impl.infer env (call v) with | .ok _ => true | .error _ => false

#guard (raw (.int 9)).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some true)
#guard (raw (.bool false)).any (fun s => (LexicalWitness.exactGraph s).isNone &&
  GraphNormalize.decision s == some false)
#guard succeeds (.int 9)
#guard !succeeds (.bool false)

-- A single fresh demand view must satisfy both domains. They do not
-- become independent alternative witnesses. Bottom can satisfy both.
def callsBoth (arg : MonoTy) : Scheme := ⟨2,
  [.subtype (.arrow .int .unit) (.arrow (.param 0) (.param 1)),
   .subtype (.arrow .bool .unit) (.arrow (.param 0) (.param 1)),
   .accepts (MonomorphicCtor.liftClosed arg) (.param 0)],.param 1⟩
#guard GraphNormalize.decision (callsBoth .never) == some true
#guard GraphNormalize.decision (callsBoth .int) == some false

-- Domain elimination must not choose a new producer view for a live slot.
def blockedCall : Scheme := ⟨2,
  [.subtype (.arrow .int .unit) (.arrow (.param 0) (.param 1)),
   .subtype (.param 0) .int],.param 1⟩
#guard GraphNormalize.decision blockedCall |>.isNone

#eval [raw (.int 9),raw (.bool false)].map (fun o => o.map (fun p =>
  (p.parameters,p.bounds.length,(GraphNormalize.view p).map (·.bounds.length),
    (GraphNormalize.working p).map (·.bounds.length),GraphNormalize.decision p)))

/-- This actual source used to require a witness heuristic: its
demand and producer constraints are separated only after safe erasure. -/
def selfAndClosedCall (last : Literal) : Expr :=
  .lam (.record [(0,.app (.var 0) (.var 0)),(1,.app (.var 1) (casesArg last))])

def selfAndClosedRaw (last : Literal) : Option (Nat × Nat × Option Bool) :=
  (SharedSourceChecksC711.raw env (selfAndClosedCall last)).map (fun s =>
    (s.parameters,s.bounds.length,GraphNormalize.decision s))

def selfAndClosedReturned (last : Literal) : Option Nat :=
  match Impl.infer env (selfAndClosedCall last) with
  | .ok s => some s.bounds.length
  | .error _ => none

#guard selfAndClosedRaw (.int 3) == some (7,3,some true)
#guard selfAndClosedRaw (.bool true) == some (7,3,some false)
#guard selfAndClosedReturned (.int 3) == some 3
#guard (GraphFreeDemand.shrink BottomCertificateC711.forcedCycle).bounds.length == 2

#print axioms closed_call_source_typed

end Yulang.Goal.GraphClosedCallChecksC712
