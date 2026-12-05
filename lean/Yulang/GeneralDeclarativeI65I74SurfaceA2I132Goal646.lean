import Yulang.GeneralDeclarativeI65I74SurfaceA2I132Repair646

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- The original declaration evidence is an output. The inherited I-128
producer written unique-head restriction stays in SourceWritten645. The
role answer binds the same public wire to the four exact original UTF-8
tokens and to the unchanged actual consumer endpoints. -/
def AnswerWritten646 (bytes : ByteArray) (q : Nat) (src : MethodSource643)
    (r : MethodReport645) (w : MethodWire646) : Prop :=
  match w with
  | .upper w o => AnswerWritten645 bytes q src r (.upper w o)
  | .noConsumerWire => AnswerWritten645 bytes q src r .noConsumerWire
  | .role b left right =>
    match src,r with
    | .second f p x l r,.role c =>
      ∃ (internal : Wire635) (z : ProducerOrigin),
        MethodAnswerWritten643 bytes q (.second f p x l r) (.second c) (.second internal) ∧
        forgetProducer z = x ∧ ProducerWritten f.shadow p z ∧
        ExactRelease f.shadow z internal.release ∧
        RoleOriginsWritten646 bytes f z left right ∧
        b = publicRole646 internal left right ∧ RoleWireModelWritten643 f l r b
    | _,_ => False

/-- I-132, scoped to the existing single-file, known-receiver grammar.
Only original bytes and occurrence are caller inputs. The checker is
related to an independent source and answer relation in both directions. -/
def ScopedKnownOriginalRoleI132646 : Prop :=
  ∀ bytes q,
    (∀ src, SourceWritten645 bytes q src →
      ∃ r w, AnswerWritten646 bytes q src r w ∧ checkKnown646 bytes q r w = true) ∧
    (∀ r w, checkKnown646 bytes q r w = true →
      ∃ src, SourceWritten645 bytes q src ∧ AnswerWritten646 bytes q src r w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
