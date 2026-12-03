import Yulang.GeneralDeclarativeI65I74SurfaceA2S5PayloadRead605

/-! A scoped structural continuation of the S5b trace, not an
operational rule for language rejection. It decodes a payload only
after the original demand actually reads a recursive outer head. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned labelKey)

def followOriginal (b : ByteArray) (q : Nat) : Option (Option Step) := do
  let trace ← runOriginal b q
  match trace with
  | .inspected _ seen@(.recordRoot i l _ _) _ =>
    let (p,_) ← rosterOriginal b q
    let step ← readAt (layoutFor p.scheme i) l (S4.bottomParams (returned i)).1 seen [.left,.left]
    return some step
  | _ => return none

/-- Independent structural case analysis, with physical port identities
kept distinct. There is no claim that an ordinary mark decides whether a
language implementation accepts, rejects, or releases output. -/
def ExactContinuation (f : File) (q : Nat) (c : Call) :
    Trace → Option Step → Prop
  | .inspected d (.recordRoot i l e port) _, some step =>
    d.callOwner = q ∧ d.itemPort = itemType q ∧
    ∃ (r : SurfaceA1Goal570.RecBinder) (arg : Nat), OriginRec f i r ∧
      c.operand = .recCall r.name arg ∧ l = labelKey r.field ∧
      e = 2 ∧ port = itemType q ∧
      step = ⟨i,l,e,port,0,returned i⟩ ∧ step.sourcePort ≠ step.targetPort
  | .inspected _ (.recordRoot _ _ _ _) _, none => False
  | _, result => result = none

/-- Separate frozen target for the structural continuation only. The
actual prepared roster and first trace are computed from the input,
not furnished by the caller. -/
def ScopedS5cOriginalPayloadContinuation605 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p seats t continuation,
      rosterOriginal b q = some (p,seats) ∧
      ExactOriginalRoster b f q c p seats ∧ runOriginal b q = some t ∧
      ExactFirstInspection b f q c p seats t ∧
      followOriginal b q = some continuation ∧ ExactContinuation f q c t continuation

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.Payload
