import Yulang.I143LetEtaTrial679

namespace Yulang.I143.C679.ActualEta
open Yulang.I142.C677 (Input Declarative infer)
open Yulang.I141.C675 (Resolved)
open CommonEffectRequestGeneration (Computation Declaration)

def choose : Declaration Empty :=
  ⟨2,31,[],.pair (.var (.inr 0)) (.var (.inr 1)),.var (.inr 0)⟩
def source (body : Resolved 1) : Input 1 :=
  ⟨[choose], [], .handler .all 0 (.request 0 (.pair (.lit .bool) (.lit .bool))) (.var 0) body⟩
def boundPair : Input 1 := source (.letE (.pair (.var 0) (.var 1)) (.var 0))
def wrongReference : Input 1 := source (.letE (.pair (.var 0) (.var 1)) (.var 1))

#guard (infer boundPair).residual.isSome
#guard (MultiRigidTrial.resume boundPair).residual.isSome
#guard (MultiRigidTrial.resume boundPair).alternatives.isEmpty
#guard (LetEtaTrial.resume boundPair).alternatives.length == 1
#guard !(LetEtaTrial.resume boundPair).residual.isSome
#guard !(LetEtaTrial.eligible wrongReference)

theorem wrong_ref_untouched : LetEta.input wrongReference = wrongReference := rfl

theorem recognition :
    LetEta.input boundPair = source (.pair (.var 0) (.var 1)) ∧
      LetEtaTrial.eligible boundPair = true :=
  ⟨rfl,rfl⟩

theorem exact_source_pair (out : Computation) :
    Declarative (source (.pair (.var 0) (.var 1))) out ↔ Declarative boundPair out :=
  recognition.1 ▸ LetEta.input_exact boundPair out

end Yulang.I143.C679.ActualEta

#print axioms Yulang.I143.C679.LetEta.widen
#print axioms Yulang.I143.C679.LetEta.let_eta
#print axioms Yulang.I143.C679.LetEta.input_exact
#print axioms Yulang.I143.C679.LetEtaTrial.resume_sound
#print axioms Yulang.I143.C679.LetEtaTrial.pending_exact
#print axioms Yulang.I143.C679.LetEtaTrial.checked_readback
#print axioms Yulang.I143.C679.ActualEta.wrong_ref_untouched
#print axioms Yulang.I143.C679.ActualEta.recognition
#print axioms Yulang.I143.C679.ActualEta.exact_source_pair
