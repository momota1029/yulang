import Yulang.GeneralDeclarativeI65I74SurfaceA2I125KnownDispatch643
import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperCore643

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

open SurfaceA1Goal570 (returned)
open Yulang.RegularSchemeInference

/-- Independent syntax and the inherited producer are unpacked inside the
original-file relation. No receiver lookup, selected impl, verdict,
return path, assignment or candidate is in this input evidence. -/
inductive MethodSource643 where
  | first (d : UpperDoc) (f : Source2) (p : ProjectionAt) (x : RawProducer)
  | second (f : Source2) (p : ProjectionAt) (x : RawProducer) (l r : Shape)

def ScopedMethodWritten643 (bytes : ByteArray) (q : Nat) : MethodSource643 → Prop
  | .first d f p x =>
    bytes = d.emit.toUTF8 ∧ d.Lex ∧ WrittenUpperMember d ∧
      q = f.consumerRow + d.form.rowShift ∧
      CanonicalMulti d.preludeOnlyText.toUTF8 f.consumerRow f ∧ UpperCoreWritten d f p x
  | .second f p x l r =>
    CanonicalMulti bytes q f ∧ NoCoreUpper f ∧ RawAuthored635 f p x l r

def FreshReadings643 (f : Source2) : Prop :=
  ∀ n, PerModelReturn f.shadow n ↔ CommonReturn f.shadow n

/-- The I-127 physical guarantees are required of the particular role
wire returned by the new dispatcher, for every applicable source row.
The guards scope both directions of each model equivalence. -/
def RoleWireModelWritten643 (f : Source2) (l r : Shape) (w : Wire635) : Prop :=
  ∀ j,
    (∀ pair, recoverPhysical635 f w j = some pair ↔ AuthPhysical635 f l r j pair) ∧
    ∀ pair, AuthPhysical635 f l r j pair →
      (∀ a i b k, pair.slot a i = pair.slot b k → a = b ∧ i = k) ∧
      (∀ v, ∃ s, PhysicalAssignment635 pair v s) ∧
      (∀ s, ∃ v, PhysicalAssignment635 pair v s) ∧
      (∀ v s, PhysicalAssignment635 pair v s →
        (PhysicalMeaning635 pair v ↔
          (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s)) ∧
      (∀ v s inputMeaning demandMeaning, PhysicalAssignment635 pair v s →
        ShapeAnchored635 pair v inputMeaning demandMeaning →
        (RecoveredTypes635 pair v inputMeaning demandMeaning ↔
          (solveWrittenInputs (physicalEdges635 pair)).Models (fun _ _ => True) s))

def MethodAnswerWritten643 (bytes : ByteArray) (q : Nat) :
    MethodSource643 → MethodReport → MethodWire → Prop
  | .first d f p x, .first c, .first w =>
    c = tellUpper d q ∧ ExactUpperRetained bytes d f p x w ∧ FreshReadings643 f
  | .second f p x l r, .second c, .second w =>
    AnswerWritten635 f p x l r c w ∧ RoleWireModelWritten643 f l r w ∧ FreshReadings643 f
  | _,_,_ => False

/-- I-125, taking the two owner decisions in I-129 into account. Each of
the two source shapes is an actual, single-file, known-receiver fragment.
The only caller inputs are whole original bytes and occurrence. Any
report and wire are claims to be checked. The unaffected I-127 branch
supplies actual physical endpoints and both model transports. -/
def ScopedKnownMethodPriorityI125643 : Prop :=
  ∀ bytes q,
    (∀ src, ScopedMethodWritten643 bytes q src →
      ∃ c w, MethodAnswerWritten643 bytes q src c w ∧ checkKnown643 bytes q c w = true) ∧
    (∀ c w, checkKnown643 bytes q c w = true →
      ∃ src, ScopedMethodWritten643 bytes q src ∧ MethodAnswerWritten643 bytes q src c w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
