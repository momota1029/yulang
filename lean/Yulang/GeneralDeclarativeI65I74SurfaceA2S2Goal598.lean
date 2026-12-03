import Yulang.GeneralDeclarativeI65I74SurfaceA2S2Prefix598

/-! Fixed S2 specification. The reference addresses source statements by
their original ordinal, rather than using the producer's zipped scan. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2

open SurfaceA2Goal594
open SurfaceA1Goal570 (Span Located receiverType itemType returned rhsType)
open S1 S1.File596 S1.Frame597

def sourceRecOrigins (f : File) : List OrdinaryOrigin :=
  (List.range f.rows.length).filterMap fun i => (I116.authoredRecAt f i).map (.recursiveRhs i)

def sourceItemOrigins (f : File) (q : Nat) (c : Call) : List OrdinaryOrigin :=
  match c.operand with
  | .recCall .. => []
  | .variant n tag => (List.range f.rows.length).filterMap fun i => do
    let s ← f.rows[i]?
    if s.value = .enum n tag then some (.namedItem q i s.span) else none

def sourceEdges (f : File) (q : Nat) (c : Call) : List (Nat × Nat) :=
  ((List.range f.rows.length).filterMap fun i =>
    (I116.authoredRecAt f i).map fun _ => (rhsType i,returned i)) ++
  ((List.range q).flatMap fun i =>
    match c.operand,I116.authoredRecAt f i with
    | .recCall n _,some r => if r.name = n then
        [(returned i,itemType q),(itemType q,returned i)] else []
    | _,_ => [])

def sourceReservations (f : File) : List Reservation :=
  (expectedRawOrder f).filterMap fun (m,raw) =>
    if m.site = .implRhs then
      some ⟨m.owner,I116.priorImplCount f m.owner,.implResult,4*f.rows.length+2*m.owner,m,raw⟩
    else if m.site = .whereRhs then
      some ⟨m.owner,I116.priorImplCount f m.owner,.whereResult,4*f.rows.length+2*m.owner+1,m,raw⟩
    else none

def ExactPrefix (f : File) (q : Nat) (c : Call) (p : Prefix) : Prop :=
  p.callOwner = q ∧
  (∃ s, f.rows[q]? = some s ∧ s.value = .call c ∧
    p.rows = .root q (c.span s.span) :: (sourceItemOrigins f q c ++ sourceRecOrigins f)) ∧
  p.equations = I116.authoredBaseRows f q c ∧
  p.edges = sourceEdges f q c ∧
  (∀ e, e ∈ p.edges ↔ BaseInterval f q c e) ∧
  p.eqAddresses = List.range p.equations.length ∧
  p.edgeAddresses = List.range p.edges.length ∧ p.preSteps = [] ∧
  p.reservations = sourceReservations f ∧
  (∀ r ∈ p.reservations, notOldInputSlot f q r.id ∧
    SourceOrigin f r.mark ∧ r.mark.site = r.kind.site ∧ r.source = r.mark.owner ∧
    r.raw = rawSpanFor r.mark) ∧
  (∀ x ∈ p.reservations, ∀ y ∈ p.reservations,
    x.id = y.id → x.source = y.source ∧ x.kind = y.kind)

/-- Fixed before the full generic producer proof. I-112 instances must
supply both original-source premises simultaneously, not an imported
typing output or an assumed successful resolution. -/
def ScopedS2OrdinarySourceLowering598 : Prop :=
  ∀ (b : ByteArray) (f : File) (q : Nat) (c : Call),
    AuthoredFile b f → CallAt f q c →
    ∃ p, lowerOriginal b q = some p ∧ ExactPrefix f q c p

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S2
