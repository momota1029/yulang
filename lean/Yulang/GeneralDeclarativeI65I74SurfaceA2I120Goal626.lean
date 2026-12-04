import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Goal622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120

/-- An authored terminal method body has the literal syntax in this
ground fragment. This is not a restriction on general Yulang method bodies. -/
def WrittenStringBody (d : Imp) : Prop :=
  ∃ text : String, d.body = .string text

/-- Add both selected terminal body rows to the independent I-119 source
evidence. The existing reference already checks the parent constructor
and, separately, the downstream literal. No executable decision is a premise. -/
def AuthoredCompletedRelease120 (f : File) (q : Nat) (claim : Claim)
    (x : OriginalRelease) : Prop :=
  AuthoredCompletedRelease622 f q claim x ∧
    WrittenStringBody x.leftImpl ∧ WrittenStringBody x.rightImpl

/-- C626, fixed for I-120: source bytes and occurrence are the only
unverified inputs to execution; the claim and wire are compared results.
The scoped source relation explicitly reads both written terminal bodies. -/
def ScopedCanonicalLiteralTerminalReleaseI120 : Prop :=
  ∀ bytes q,
    (∀ f, CanonicalSource bytes f q → ∀ claim x,
      AuthoredCompletedRelease120 f q claim x → OriginalAfterRead622 f claim x →
      ∃ w, ExactReleaseWire622 f claim x w ∧ checkOriginal bytes q claim w = true) ∧
    (∀ claim w, checkOriginal bytes q claim w = true →
      ∃ f x, CanonicalSource bytes f q ∧ AuthoredCompletedRelease120 f q claim x ∧
        OriginalAfterRead622 f claim x ∧ ExactReleaseWire622 f claim x w)

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
