import Yulang.GeneralDeclarativeI65I74SurfaceA2I130Repair645

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- This is a scope of a source judgment, not a declaration ban:
the same-file upper envelope requires a matching member, and every
binary impl's written role must declare the requested method. An extended
envelope without a matching member cannot use the old role fallback. -/
def UpperFileScope645 (d : UpperDoc) (f : Source2) : Prop :=
  WrittenUpperMember d ∧
  ∀ (j : Nat) (v : Impl2), f.rows[j]? = some (.impl v) →
    ∃ (ri : Nat) (r : Role2), f.rows[ri]? = some (.role r) ∧
      r.declaration.name = v.role ∧ r.arity = 2 ∧ r.declaration.method = d.request

def SourceWritten645 (bytes : ByteArray) (q : Nat) (src : MethodSource643) : Prop :=
  ScopedMethodWritten643 bytes q src ∧
  match src with
  | .first d f _ _ => UpperFileScope645 d f
  | .second _ _ _ _ _ => True

/-- The independent side reads only written names, declaration and call
locations, and the authored proof relations. It does not call the lowering,
the executable selector, or the checker. -/
def AnswerWritten645 (bytes : ByteArray) (q : Nat) :
    MethodSource643 → MethodReport645 → MethodWire645 → Prop
  | .first d f p x,.upper r,.upper w o =>
      ¬ FirstTierCollisionWritten645 d ∧
      ∃ (internal : UpperWire) (z : ProducerOrigin),
        MethodAnswerWritten643 bytes q (.first d f p x) (.first r) (.first internal) ∧
        forgetProducer z = x ∧ ProducerWritten f.shadow p z ∧
        ExactRelease f.shadow z internal.release ∧ ExactRead f.shadow z internal.rawRead ∧
        RetainedOriginsWritten645 bytes d f z o ∧ o.readUse = internal.originalUse ∧
        w = publicUpper645 internal o
  | .first d _ _ _,.upperAmbiguous k field withSite,.noConsumerWire =>
      k = q ∧ ∃ c v, d.form = .companion c v ∧
        c.label = d.request ∧ c.method = d.request ∧
        field = nominalFieldSite645 c ∧ withSite = d.memberSite ∧
        bytes.extract field.lo field.hi = d.request.toUTF8 ∧
        bytes.extract withSite.lo withSite.hi = d.request.toUTF8
  | .second f p x l r,.role a,.role b =>
      MethodAnswerWritten643 bytes q (.second f p x l r) (.second a) (.second b)
  | _,_,_ => False

/-- I-130 boundary: whole original bytes and the occurrence are the caller
inputs. Upper ambiguity and role K2 are distinct results; claims carry no
caller-supplied candidate list, winner, provenance or solved model. -/
def ScopedKnownOriginalI130645 : Prop :=
  ∀ bytes q,
    (∀ src, SourceWritten645 bytes q src →
      ∃ r w, AnswerWritten645 bytes q src r w ∧ checkKnown645 bytes q r w = true) ∧
    (∀ r w, checkKnown645 bytes q r w = true →
      ∃ src, SourceWritten645 bytes q src ∧ AnswerWritten645 bytes q src r w)


end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
