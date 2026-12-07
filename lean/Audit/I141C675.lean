import Yulang.I141ResolvedCore675

/-! These are executable AST controls in the frozen round. They do not prove
the general soundness contract. A pure computation argument is probed by an
actual application in the AST, not by modifying generated constraints. -/
namespace Yulang.I141.C675.Audit
open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Declaration Declarations)

def coin : Declaration Empty :=
  ⟨0, 17, [], .base .unit, .base .bool⟩

def exprInput (body : Resolved 1) : Input 1 :=
  ⟨[coin], [], body⟩

def pureBool : CompTerm Empty := CompTerm.pure (.base .bool)
def pureGate : CompTerm Empty := CompTerm.pure (CompTerm.arrow pureBool pureBool)
def throughPureGate (body : Resolved 1) : Input 1 :=
  ⟨[coin], [pureGate], .app (.var 0) body⟩

def identity : Resolved 1 := .lam (.var 0)
def request : Resolved 1 := .request 0 (.lit .unit)
def application : Resolved 1 := .app identity request
def badApplication : Resolved 1 := .app (.lit .int) request
def handler : Resolved 1 := .handler .all 0 request (.var 0) (.lit .bool)
def handlerReemits : Resolved 1 := .handler .all 0 request (.var 0) request
def wrongPayload : Resolved 1 := .request 0 (.lit .int)
def pairAccess : Resolved 1 := .fst (.pair (.lit .bool) (.lit .int))
def recoveredField : Resolved 1 :=
  .field 5 (.record 5 (.lit .bool) .emptyRecord)
def protects : Resolved 1 := .boundary (.protect 0 (.only [])) request
def releases : Resolved 1 := .boundary (.release 0 (.only [])) protects
def protectedHandler : Resolved 1 := .handler .all 0 protects (.var 0) (.lit .bool)
def releasedHandler : Resolved 1 := .handler .all 0 releases (.var 0) (.lit .bool)
def letIdentity : Resolved 1 :=
  .letE identity (.pair (.app (.var 0) (.lit .int)) (.app (.var 0) (.lit .bool)))

def Outcome.summary : Outcome scopes → String
  | .malformedDeclarations => "malformed declarations"
  | .rejected => "rejected (no returned clause family)"
  | .deferred _ => "deferred (formula retained)"
  | .inferred _ => "inferred"

def summary (input : Input scopes) : String :=
  Outcome.summary (infer input)

def Outcome.tag : Outcome scopes → Nat
  | .malformedDeclarations => 0
  | .rejected => 1
  | .deferred _ => 2
  | .inferred _ => 3

def tag (input : Input scopes) : Nat := Outcome.tag (infer input)

set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

#eval summary (exprInput identity)
#eval summary (exprInput application)
#eval summary (throughPureGate application)
#eval summary (exprInput badApplication)
#eval summary (exprInput handler)
#eval summary (throughPureGate handler)
#eval summary (throughPureGate request)
#eval summary (throughPureGate handlerReemits)
#eval summary (exprInput wrongPayload)
#eval summary (exprInput pairAccess)
#eval summary (exprInput recoveredField)
#eval summary (exprInput protects)
#eval summary (exprInput releases)
#eval summary (throughPureGate protectedHandler)
#eval summary (throughPureGate releasedHandler)
#eval summary (exprInput letIdentity)

-- These guards evaluate the actual entry on freshly defined AST inputs.
#guard ([tag (exprInput identity), tag (exprInput application),
  tag (throughPureGate application), tag (exprInput badApplication),
  tag (exprInput handler), tag (throughPureGate handler),
  tag (throughPureGate request), tag (throughPureGate handlerReemits),
  tag (exprInput wrongPayload), tag (throughPureGate protectedHandler),
  tag (throughPureGate releasedHandler)] == [3, 3, 1, 1, 3, 3, 1, 1, 1, 1, 3])
#check ResolvedRecursiveCoreSoundnessI141C675
#print ResolvedRecursiveCoreSoundnessI141C675
#print axioms ResolvedRecursiveCoreSoundnessI141C675
#print axioms Declarative
#print axioms infer
#print axioms Alternative.instantiate
end Yulang.I141.C675.Audit
