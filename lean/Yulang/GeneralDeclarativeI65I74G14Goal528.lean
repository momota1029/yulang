import Yulang.GeneralDeclarativeI65I74G14ProjectionWire528
import Yulang.GeneralDeclarativeI65I75EndpointHeadPremises423
import Yulang.GeneralDeclarativeI65I74G12ExactElectedFrame526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (Capture InInterval)
open GeneralDeclarations (Equation)
open GeneralDeclarativeRecordChannel330 (project)
open CommonNominalFullCarrier (Ty Equivalent mask)
open RetainedFull445 (FullProblem)

/-- Provenance of one requested observation in the exact original frame.
The lane is supplied by the checked observer plan, not guessed from
the recorded wire or introduced as a new surface language construct. -/
structure OriginalProjection528 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (i : Fin q.demand.outputs.length) where
  argumentOrdinal : Fin q.demand.arguments.length
  label : Nat
  fieldBinder : Nat
  tailBinder : Nat
  distinct : fieldBinder ≠ tailBinder
  patternAt : f.decl.head[argumentOrdinal.val]? =
    some (.record label (.var fieldBinder) (.var tailBinder))
  observed : EndpointHead423.Inputs s q.demand.arguments[argumentOrdinal] label
  lane : ProjectionLane528
  eq : Equation
  authored : eq ∈ f.decl.associated
  named : eq.name = q.demand.outputs[i].name
  use : eq.rhs = .var (if lane = .residual then tailBinder else fieldBinder)

def OriginalProjection528.wire {s q f i} (o : @OriginalProjection528 s q f i) : ProjectionWire528 :=
  let a := q.demand.arguments[o.argumentOrdinal]
  ⟨q.occurrence,f.ordinal,o.argumentOrdinal.val,i.val,q.demand.outputs[i].target,
    q.demand.outputs[i].name,o.eq.id,o.fieldBinder,o.tailBinder,
    o.label,o.lane,o.lane.hidden o.label,a.lower,a.center,a.upper,
    o.observed.lower.field,o.observed.lower.residual,o.observed.upper.field,o.observed.upper.residual,
    o.observed.lower.origin.issuer,o.observed.upper.origin.issuer⟩

def readActualProjection528 (w : ProjectionWire528) (m : Model) : Option Ty :=
  let ty := (m.assignment w.center).1
  match w.lane with
  | .required => project w.label false w.hidden ty
  | .optional => project w.label true w.hidden ty
  | .residual => some (mask w.hidden ty)

def BoundAtOriginalEndpoints528 {s q f i} (o : @OriginalProjection528 s q f i)
    (m : Model) (v : Ty) : Prop :=
  match o.lane with
  | .required | .optional =>
    InInterval (m.assignment o.observed.lower.field).1 (m.assignment o.observed.upper.field).1 v
  | .residual =>
    InInterval (mask [o.label] (EndpointHead423.value o.observed.lower m))
      (mask [o.label] (EndpointHead423.value o.observed.upper m)) v

def RetainedProjectionMeans528 (w : ProjectionWire528) (m : Model) : Prop :=
  ∃ v, readActualProjection528 w m = some v ∧ Equivalent (m.assignment w.target).1 v

def FitsWithProjections528 (p : FullProblem) (rows : List ProjectionWire528) (m : Model) : Prop :=
  FitsFull p.state m ∧ ∀ w ∈ rows, RetainedProjectionMeans528 w m

def ExactProjectionTape528 {s q} {f : AuthoredBodyFrame393 s q}
    (sources : ∀ i : Fin q.demand.outputs.length, OriginalProjection528 f i)
    (rows : List ProjectionWire528) : Prop :=
  rows = List.ofFn fun i => (sources i).wire

/-- Finite original projection goal, without a slot or a literal
origin at the record center, and without adding an election rule. -/
def G14Goal : Prop :=
  SourceSupport502.SourceSupply522 →
  ∀ (p : FullProblem) (ledger : SourceSupport502.SourceLedger502 p)
    (read : MergedAmbiguity522.G09OriginalReader522 ledger)
    (gate : Option CandidateTape485.PreElection485) (seat : OriginalElection524.Seat524)
    (f : OriginalDefault526.SelectedOutputFrame526 read seat)
    (_ : OriginalElection524.ExactG10Winner524 read gate seat)
    (sources : ∀ i : Fin p.old.root.demand.outputs.length, OriginalProjection528 f.frame i),
    ∃ (rows : List ProjectionWire528) (check : List ProjectionWire528 → Bool),
      ExactProjectionTape528 sources rows ∧
      (∀ ws, check ws = true ↔ ExactProjectionTape528 sources ws) ∧
      (∀ m, FitsFull p.state m → ∀ i, ∃ v,
        readActualProjection528 (sources i).wire m = some v ∧ BoundAtOriginalEndpoints528 (sources i) m v) ∧
      (∀ m, FitsWithProjections528 p rows m ↔
        FitsFull p.state m ∧ ∀ i, ∃ v,
          readActualProjection528 (sources i).wire m = some v ∧
          BoundAtOriginalEndpoints528 (sources i) m v ∧
          Equivalent (m.assignment p.old.root.demand.outputs[i].target).1 v)

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
