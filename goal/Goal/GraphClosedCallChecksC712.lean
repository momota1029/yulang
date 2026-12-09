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

def duplicatedCallback : Expr :=
  .caseE (.lit .unit) [(.wildcard,.var 2),(.wildcard,.var 2)]
def callbackRecord : Expr := .record [(0,.app duplicatedCallback (.var 1))]
def delayedRecord : Expr := .lam (.app (.lam callbackRecord) (.lit .unit))
def expectedRecord : MonoTy := .record (.cons 0 .bool .nil)

theorem delayedRecord_body_typed :
    LocalTyping [] (.parameter (.int : Demand)::env.locals.map Binding.signature)
      (.app (.lam callbackRecord) (.lit .unit)) expectedRecord := by
  let ctx : List Binding := .parameter (.any : Demand):: .parameter (.int : Demand)::env.locals.map Binding.signature
  have readF : LocalTyping [] ctx (.var 2) (.arrow .int .bool : MonoTy) :=
    LocalTyping.var rfl (BindingTyping.signature (ComputedLet.signature_instance _))
  have readX : LocalTyping [] ctx (.var 1) (.int : Demand) :=
    LocalTyping.var rfl (BindingTyping.parameter (fun _ _ _ h => h))
  have branch : LocalTyping [] ctx duplicatedCallback (.arrow .int .bool : MonoTy) :=
    LocalTyping.caseE (LocalTyping.lit (value := .unit)) (by simp)
      (.inl ⟨(.wildcard,.var 2),List.mem_cons_self,rfl⟩)
      (ArmsTyping.cons (locals := []) rfl readF (ArmsTyping.cons (locals := []) rfl readF ArmsTyping.nil))
  have body : LocalTyping [] ctx callbackRecord expectedRecord :=
    LocalTyping.record (.cons (LocalTyping.app branch readX) .nil)
  exact LocalTyping.app (LocalTyping.lam body)
    (LocalTyping.check (LocalTyping.lit (value := .unit)) (FunctionOrder.acceptsAny _ _))

theorem delayedRecord_typed : Typing env delayedRecord (.arrow .int expectedRecord) :=
  LocalTyping.lam delayedRecord_body_typed

def consumedRecord : Expr :=
  .lam (.field (.app (.lam callbackRecord) (.lit .unit)) 0)

theorem consumedRecord_typed : Typing env consumedRecord (.arrow .int .bool) :=
  LocalTyping.lam (LocalTyping.field delayedRecord_body_typed)

def consumedRecordAccepted : Bool :=
  match Impl.infer env consumedRecord with | .ok _ => true | .error _ => false

#guard (SharedSourceChecksC711.raw env consumedRecord).any
  (fun packet => packet.parameters == 8 && packet.bounds.length == 4 &&
    GraphNormalize.decision packet == some true)
#guard consumedRecordAccepted

def delayedRecordAccepted : Bool :=
  match Impl.infer env delayedRecord with | .ok _ => true | .error _ => false

#guard (SharedSourceChecksC711.raw env delayedRecord).any
  (fun packet => packet.parameters == 7 && packet.bounds.length == 3 &&
    GraphNormalize.decision packet == some true)
#guard delayedRecordAccepted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem consumedRecord_returns :
    ∃ result, Impl.infer env consumedRecord = .ok result := by
  have yes : consumedRecordAccepted = true := by cbv
  unfold consumedRecordAccepted at yes
  cases result : Impl.infer env consumedRecord with
  | ok s => exact ⟨s,rfl⟩
  | error why => simp [result] at yes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem delayedRecord_returns :
    ∃ result, Impl.infer env delayedRecord = .ok result := by
  have yes : delayedRecordAccepted = true := by cbv
  unfold delayedRecordAccepted at yes
  cases result : Impl.infer env delayedRecord with
  | ok s => exact ⟨s,rfl⟩
  | error why => simp [result] at yes

abbrev nestedCeilingUse : Scheme :=
  ⟨2,[.subtype (.record (.cons 0 (.param 0) .nil)) (.param 1),
    .accepts .bool (.record (.cons 0 (.param 1) .nil))],.param 1⟩

#guard (GraphFreeDemand.bridge nestedCeilingUse).isNone

-- A result slot constrained later is not a free ceiling.
abbrev usedRecordCeiling : Scheme :=
  ⟨2,[.subtype (.record (.cons 0 (.param 0) .nil)) (.param 1),
      .subtype (.param 1) .int],.param 1⟩
#guard (GraphFreeDemand.shrink usedRecordCeiling).bounds.length == 2

#print axioms delayedRecord_typed
#print axioms consumedRecord_typed
#print axioms delayedRecord_returns
#print axioms consumedRecord_returns

#print axioms closed_call_source_typed

end Yulang.Goal.GraphClosedCallChecksC712
