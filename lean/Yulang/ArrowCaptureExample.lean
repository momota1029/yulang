import Yulang.ArrowRequirements
import Yulang.ArrowDictionaryExample

/-!
Put the same ill-typed sibling on both sides of the selected call.
The first outer slot is private. The second is captured twice. A
recursive group and then a second helper supply the operation payload
to the method. These are executable checks of publication and routing.
The distinction between publication and satisfying the public scheme
is stated in ArrowRequirements.
-/
namespace Yulang.UnifiedInference.ArrowPackets.CaptureExample
open Witness (machine api)
open QualifiedExecution.Call (db caller)
open Roles.Examples (display)

private def exampleSource : Assurance.Source 1 Nat Nat Empty where
  outer := [.inr (.mono (.pure (.base .int))),.inl (.mono (.pure (.base .int)))]
  indices := [1,1]
  helpers := [.group (.lam (.var 2)) (.finish (.var 0)), .finish (.var 0)]
  methods _ := some (.finish (.lam (.app (.request 7 (.var 1)) (.lit 23))))
  requires := [display (.var 0)]
  body := .finish (.app (.var 0) (.lit 999))

private def sibling : Session.Call 1 Nat Nat Empty :=
  ⟨⟨[],[display (.var 2)],.finish (.var 99)⟩,[]⟩

private def runExample (src : Assurance.Source 1 Nat Nat Empty) (x : Nat) :=
  Assurance.run db src (caller true) [.value (.leaf 0),.value (.leaf x)] [sibling] [sibling]

private def compileExample (src : Assurance.Source 1 Nat Nat Empty) :=
  (Assurance.compile db machine api src 1 [sibling.query] [sibling.query]).isSome

private def observe : Nat → Job 1 Nat Nat → Head 1 Nat Nat
  | 0,j => next machine j
  | i+1,j => match next machine j with
    | .step y => observe i y
    | event => event

def response (x : Nat) : Option (Nat × Nat) := do
  let start ← runExample exampleSource x
  let .request _ value stack := observe 40 start | none
  let .done (.leaf a) := observe 40 (plug stack value) | none
  let .done (.leaf b) := observe 40 (plug stack (.closure (.var 0) [])) | none
  return (a,b)

#guard compileExample exampleSource
#guard !compileExample {exampleSource with indices := [0]}
#guard !compileExample {exampleSource with indices := [2]}
#guard !compileExample {exampleSource with methods := fun _ => none}
#guard compileExample {exampleSource with helpers := [.finish (.request 7 (.lit 1))]}

theorem responds (x : Nat) : response x = some (x,23) := by
  with_unfolding_all rfl

end Yulang.UnifiedInference.ArrowPackets.CaptureExample
